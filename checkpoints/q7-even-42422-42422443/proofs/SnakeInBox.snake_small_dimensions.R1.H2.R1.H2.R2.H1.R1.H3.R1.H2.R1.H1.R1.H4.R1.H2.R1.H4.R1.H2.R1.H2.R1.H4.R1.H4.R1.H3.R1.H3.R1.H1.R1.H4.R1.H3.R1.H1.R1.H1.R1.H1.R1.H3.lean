import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 990893084097576996) (lf 90117)) (node (lf 15100813471) (lf 927828389891653660) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 8855446060660679245876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 16846028880) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3457387) (lf 1802302) (lf 2885787659)) (node (lf 33538393350181) (lf 15435874332) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 8855446074954330406990) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 999913475881435148) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 1144001175697211422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 9150611968144450551838) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482329) (lf 9298276032309361573990) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 990879888884105236) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 13691297868) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 8265060175009817395246) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 1022418281220735008) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902529086) (lf 7969714100451206758426) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3309887) (lf 96768163708966) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 138546786959388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 117660227125306) (lf 14564270277) (lf 14564270277)) (node (lf 16175112361) (lf 78074720927756) (lf 16175112361) (lf 16175112361))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 14765654096) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 1144040757645852700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 139652339056726) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 990876589946519566) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 131950321729580) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416606359) (lf 1144013269854748716) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 124809334849548) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 999902481301864468) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 1144027563506122757) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 123156980039726) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621381278) (lf 1022431475628900388) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293449) (lf 999902481704517658) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3408207) (lf 118759067680816) (lf 188423)) (node (lf 15503515811) (lf 918836583665713180) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 9372080998813587701818) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133264657432618) (lf 6493974566855176880140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 8412526032412612132894) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595533) (lf 136354475212896) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177905) (lf 990888684574605326) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777031044682629126) (lf 1008901983103090734) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308765289616048152) (lf 1080977167783411756) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976533143) (lf 1022435872601735188) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130777) (lf 122060555845652) (lf 16712130777) (lf 16712130777))) (node (node (lf 17044242358287) (lf 15436128358) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 102266661453876) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1022435874480783408) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277077) (lf 999895885037305888) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3473761) (lf 108864268189756) (lf 1384583)) (node (lf 1384613) (lf 1144026463994478620) (lf 1384613) (lf 1384613)) (node (lf 121509793800333) (lf 9371954907919625748556) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 999900281741705228) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 810734803405406238) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 8855364983772758523934) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 139654889193596) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056439) (lf 14765113358) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 1080962875541815348) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399027) (lf 1144037459110920236) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272279) (lf 16845553686) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065756268) (lf 101165136543766) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 999887088878043286) (lf 1035953267547095140) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412634141899923931268) (lf 9298086853637220974644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426148) (lf 15235252284) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162407) (lf 7674728328156437577760) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 122056797044772) (lf 286731)) (node (lf 1335331) (lf 1116979577059786780) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 16846094424) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403029131) (lf 3408241) (lf 118760409858116) (lf 10403029131)) (node (lf 33538124849165) (lf 17046683676) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 8855473096552094679118) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 122060555780108) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 102263507337260) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 810743593928343596) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 1022401787203895308) (lf 16443449493) (lf 16443449493)) (node (lf 2040053) (lf 999889287162134548) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 1117004866700378188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33538661785629) (lf 113261375242286) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862871) (lf 1022431475360464928) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204511772894) (lf 990882088310046746) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1597587) (lf 3227973) (lf 120957419634726) (lf 1597587)) (node (lf 1026913085091496068) (lf 11677319196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1777865) (lf 123157785346106) (lf 1777865) (lf 1777865)) (node (lf 16712081577) (lf 6493920523659648335884) (lf 16712081577) (lf 16712081577))) (node (node (lf 79174300680324) (lf 3375485) (lf 14899937368) (lf 79174300680324)) (node (lf 97318524477583) (lf 1144050653250650140) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718383) (lf 720654009865863182) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 139647037456428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12013854871) (lf 1008908577555300396) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748167) (lf 15234859020) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 972858889278570516) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 14362386518) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685090993) (lf 138550143057966) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 16845668388) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 10335272986) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3178833) (lf 122058139222072) (lf 1237127)) (node (lf 2751782949) (lf 1026922976333217820) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531337228) (lf 8855365009061525962828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 990879888347234316) (lf 1941707) (lf 1941707))) (node (node (lf 113811198697611) (lf 95666571690012) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702697) (lf 9371756724247253647390) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353743) (lf 136354743648356) (lf 132506252353743) (lf 132506252353743)) (node (lf 974965) (lf 990895281644470286) (lf 974965) (lf 974965))) (node (node (lf 10671562903) (lf 1116988374160179246) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 1080981565829988396) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 15234924564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114361) (lf 999883789738131478) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521357615255) (lf 16644104312) (lf 88521357615255) (lf 88521357615255)) (node (lf 8338874188302428700867) (lf 9371783757939645825076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 1130506872911527992) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211543) (lf 101165807632416) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3391845) (lf 118759872987196) (lf 1384581)) (node (lf 1400875) (lf 1026933971449659420) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 9371972922318135263308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 990895281510252556) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 927828393583034398) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 9150548917749667250206) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9298194964217533874272) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 7969669061156398088212) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 1144013270325116980) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 1135039055815114796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 1022425977399590938) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664395965) (lf 122055857520662) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 1135033558861054054) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 8855401024664405458996) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 811070) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 108862389141536) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 990906278237306916) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 102258474057756) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 112162668904506) (lf 5436416069) (lf 5436416069)) (node (lf 15504023753) (lf 2056412) (lf 15504023753) (lf 15504023753))) (node (node (lf 11476787339) (lf 3539313) (lf 999913479773749318) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1135030259721961500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 9298276019115222040654) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 113258623778860) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1135002771930857516) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691524) (lf 1022413881831981068) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549813) (lf 999895884231999508) (lf 16980549813) (lf 16980549813))) (node (node (lf 86871821664394) (lf 963883579015348302) (lf 86871821664394) (lf 86871821664394)) (node (lf 11658617006051033448476) (lf 9298086850338686091310) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 140202833862815) (lf 124809469231136) (lf 140202833862815) (lf 140202833862815)) (node (lf 3416479) (lf 96767358402586) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3211591) (lf 101166881374256) (lf 172037)) (node (lf 1368103) (lf 918833285130780700) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 136351925076026) (lf 13758980291) (lf 13758980291)) (node (lf 1117019166727536808) (lf 999880490532110348) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 792729753094504590) (lf 10603560990) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62128917192781) (lf 8855473100950141190230) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171696) (lf 87970459942926) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12147925139) (lf 927837189676056622) (lf 12147925139) (lf 12147925139)) (node (lf 135252279705750) (lf 1144016568389681196) (lf 135252279705750) (lf 135252279705750)) (node (lf 122610110881943) (lf 124809334865934) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 999906879348441108) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020865789331144716) (lf 1080981567239487574) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103366442483872) (lf 9371954891426951331886) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401054597152) (lf 124805710331942) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 118757591285786) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3178841) (lf 114361557975096) (lf 335889)) (node (lf 3825541157) (lf 1144016568389681180) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 8265105227498765598796) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 7231862344203410636812) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 113258757996572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 7600977379558972555294) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 136354877866086) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 122055320649742) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 837768495663366196) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 15033172012) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1022407285433204758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 7969714098252183502870) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326807) (lf 17046741118) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940559313576148996) (lf 8855355988668131672116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 1022424880169648188) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 999902482107170848) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646737) (lf 3359079) (lf 122058944577598) (lf 1646737)) (node (lf 11745452195) (lf 14362001436) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 8855401038958056620110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 936825693676224524) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 10604306462) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 131951999451166) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 9372081019704308629600) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 12483354682) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450858) (lf 98967723868206) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272217) (lf 138003474497562) (lf 15101272217) (lf 15101272217)) (node (lf 1139548161054572732) (lf 108861718052886) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10625473221738958618640) (lf 1135043454599921784) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118211393167559) (lf 125356405981236) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 16845930564) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 999917875270189088) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 14765293604) (lf 1138823)) (node (lf 8338730055520019054755) (lf 123151745122332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 9150503897146556252218) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 6493893502061884063756) (lf 16711999689) (lf 16711999689))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 14765572166) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1117018059967332380) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 126458199326806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 990874390923231246) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 123154228576300) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 12080021548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269451923604) (lf 76972458229772) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 999900282278576148) (lf 2023543) (lf 2023543))) (node (node (lf 837756402512576650) (lf 1080977169327194190) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16980091061) (lf 8486466139891008454702) (lf 16980091061) (lf 16980091061)) (node (lf 140202699514015) (lf 16845635616) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178761) (lf 846761396502233114) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3391821) (lf 7969876242132420296752) (lf 1220741)) (node (lf 11745435815) (lf 1080962874132037660) (lf 11745435815) (lf 11745435815)) (node (lf 927853687049044106) (lf 9298167921729048674362) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893003) (lf 6936669403027247153164) (lf 893003) (lf 893003))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071953480082833550) (lf 95668115193886) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 101553901350691461298454544) (lf 9372062999808240975958) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792527724592) (lf 990883187016384526) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10256524826167014998022) (lf 963865983540641799) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515577) (lf 1117004865827602476) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 1022405086275698708) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 999913476418306068) (lf 2023639) (lf 2023639))) (node (node (lf 34636831121435) (lf 15033475168) (lf 34636831121435) (lf 34636831121435)) (node (lf 12349472928) (lf 9372026949020989390894) (lf 12349472928) (lf 12349472928)) (node (lf 123710025179345) (lf 1022418282294476848) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 999889287967440928) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 14899675192) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 1026932871938015260) (lf 12416524455) (lf 12416524455)) (node (lf 130306960662733) (lf 131955086458956) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056395) (lf 990888684440387596) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 125353251864604) (lf 1140973581) (lf 1140973581)) (node (lf 1482931) (lf 9150503881753393463326) (lf 1482931) (lf 1482931)) (node (lf 132506252353737) (lf 138554572243056) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056437) (lf 108861181181966) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 16912449580) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882073) (lf 1022418280549646358) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072827) (lf 999889287296352278) (lf 2072827) (lf 2072827))) (node (node (lf 122606218076303) (lf 1080987064797626464) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758963909) (lf 8412643138097551884340) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 1022435875286089788) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 972865486348337184) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7379454317793767374980) (lf 3506535) (lf 122059749982270) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1135024762163740700) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 131955220676686) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980517101) (lf 9395748876) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 1080950781048127518) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 8855446048566051340318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 9372063007504822370404) (lf 14564352149) (lf 14564352149)) (node (lf 8389599349) (lf 6789122476433113088020) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 1135009369605242938) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 102266258800686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930329) (lf 16845586458) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884832141422) (lf 14899396630) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805829785) (lf 783713199668314140) (lf 10805829785) (lf 10805829785)) (node (lf 127007486173379) (lf 138550545711156) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400242012121219110) (lf 1022435876628267088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309873) (lf 14899478560) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 999900283352317988) (lf 90119)) (node (lf 15100813465) (lf 10603446300) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 124809335472216) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3506539) (lf 1818686) (lf 5033271307)) (node (lf 26941055082509) (lf 16107044892) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606508239) (lf 9298167932724164952142) (lf 131406606508239) (lf 131406606508239)) (node (lf 1135039063399366860) (lf 114358605185036) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1204243) (lf 1144001175831429150) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 9371981904228622581790) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836757) (lf 9372081028500401651824) (lf 14832836757) (lf 14832836757)) (node (lf 7852564533) (lf 999887088138846228) (lf 7852564533) (lf 7852564533))) (node (node (lf 7969822190145161576596) (lf 1035940073407561804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 8855355985369596788782) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353229) (lf 1022420480244023328) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388959) (lf 990879889286758426) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335435) (lf 3350935) (lf 101166210285606) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 139646432804892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646789) (lf 8265105217603160948794) (lf 1646789) (lf 1646789)) (node (lf 16711983305) (lf 5682263784414951669772) (lf 16711983305) (lf 16711983305))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 14899871824) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 1135039055815114780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 8412724221582542372950) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 999883789201260558) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 136348368306220) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416508055) (lf 918836583665713196) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419557713788950) (lf 124809469067276) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 103364025614356) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025429) (lf 1144027563506122759) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216607263) (lf 125356003328046) (lf 69823216607263) (lf 69823216607263)) (node (lf 9371954918370892693662) (lf 1022435873675477028) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326217) (lf 103364428267546) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3440975) (lf 14765391920) (lf 319495)) (node (lf 15503581351) (lf 927843783054671900) (lf 15503581351) (lf 15503581351)) (node (lf 12248998395249496195084) (lf 7896134317226884448332) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958125) (lf 6936696424625011425292) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695672361) (lf 8855247890182446678046) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 138553498501216) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 999895883829346318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87421443301523) (lf 1035923580867362862) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405189058262794264) (lf 1135020364117164076) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804653068439) (lf 124809334915092) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130745) (lf 14765162516) (lf 16712130745) (lf 16712130745))) (node (node (lf 34636696870935) (lf 16107217008) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 11811971120) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293461) (lf 96767761055776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3490145) (lf 990906279847919676) (lf 1646727)) (node (lf 12416589993) (lf 963883575726948380) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 8855464088253328293964) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 101164465455116) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 837756401169678366) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 9150512888952648220702) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966672) (lf 8855464099248444571744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023651) (lf 14899331086) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 1116991672560844852) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 1080989262411497516) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 1022405086678351898) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 990895282181341206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999887088878043278) (lf 1080989263820882020) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 9371873829932193398836) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 16845865020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 7969876233336327274528) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 11006361636) (lf 548875)) (node (lf 2617548835) (lf 1134993975837704220) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 9372062981116543303732) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 15235530972) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3441009) (lf 122060556238916) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 1026943867054456860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439694991) (lf 9371981930616901648462) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 14765096972) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 102263641554988) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 918829986595848236) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482309) (lf 1022405085738827788) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 90169885884436) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776339) (lf 1135019265209892940) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 8265069182209072152622) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162911) (lf 1022435873407041568) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204511707358) (lf 999889287564787738) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1597603) (lf 3260741) (lf 11140579366) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1008901980485435420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 1117024664420122824) (lf 6936642381429482881036) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 918813498284261508) (lf 3391869) (lf 1818844) (lf 918813498284261508)) (node (lf 131403519221927) (lf 1144052852273938460) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434513) (lf 9371954913417183887446) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 7674566188674247294990) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331460) (lf 810743599364210734) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16577257623) (lf 1080966172666970156) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748119) (lf 16845471756) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 120956211675156) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 14362402902) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090977) (lf 139649654702126) (lf 12685090977) (lf 12685090977)) (node (lf 193520556769360) (lf 1022413883576811558) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260685) (lf 999906879751094298) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3244369) (lf 12348538936) (lf 1368199)) (node (lf 3288670247) (lf 1080966172666970140) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 9150512914241415659596) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 999887087601975308) (lf 1941675) (lf 1941675))) (node (node (lf 113811198828687) (lf 98964972404764) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 102265185058846) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573265) (lf 138553766936676) (lf 123709085573265) (lf 123709085573265)) (node (lf 958563) (lf 103363622961166) (lf 958563) (lf 958563))) (node (node (lf 118208171548823) (lf 1135002772535476270) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515689) (lf 1117010363385823276) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061571222) (lf 16845537300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 84672461881366) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521357615247) (lf 16912523388) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 7600977391653600460852) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 1022435875017654328) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227927) (lf 7674692299359418548256) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3424613) (lf 122060556173372) (lf 1646725)) (node (lf 3154485291) (lf 1035941170838618140) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 9298194953222417596492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 999902480764993548) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 927828393717252126) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 9371981940512506298464) (lf 1761491) (lf 1761491)) (node (lf 2056403) (lf 82473304375316) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 918836587491065914) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 1135043453861691436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 1022431474957811738) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104127525053) (lf 10066837526) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53328528793629) (lf 1144040758250029158) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 9150548929844295155764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1859646) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 7969930276531855818784) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 999913477492047908) (lf 1138821)) (node (lf 12013838499) (lf 112155286667292) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 8265060181606887161914) (lf 5973286981) (lf 5973286981)) (node (lf 16712081639) (lf 1859806) (lf 16712081639) (lf 16712081639))) (node (node (lf 13624270987) (lf 3424627) (lf 114362497499206) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 1144037459110920220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131406606491791) (lf 9372062995410194464846) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735119) (lf 5682272792713718054926) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 117656670355500) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 837768490630152236) (lf 134702322458773) (lf 134702322458773)) (node (lf 990910679371776148) (lf 1022418279878557708) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007269) (lf 96766955749396) (lf 2007269) (lf 2007269))) (node (node (lf 102265185853586) (lf 13825515598) (lf 102265185853586) (lf 102265185853586)) (node (lf 12685107381) (lf 9371873826633658515502) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579599) (lf 138003608764448) (lf 140202699579599) (lf 140202699579599)) (node (lf 3449251) (lf 990893083426488346) (lf 3449251) (lf 3449251)))) (node (node (node (lf 303109) (lf 3260743) (lf 103365904662576) (lf 303109)) (node (lf 10846892702916925472774) (lf 927840484519739420) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980235) (lf 138550948364346) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664419893416) (lf 81373255860236) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082866342) (lf 1116979577059901470) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62127843418129) (lf 9150621006130030886998) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 999889286759481358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147957909) (lf 927837189810274350) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675349635222) (lf 13690830892) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415303) (lf 15234875406) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 107762072190996) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 1117010364258517078) (lf 1302559) (lf 1302559)) (node (lf 12617973936) (lf 8855473078959908634670) (lf 12617973936) (lf 12617973936)) (node (lf 123710025212121) (lf 1022425978204897318) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 122060555894810) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335897) (lf 3211609) (lf 118759604551736) (lf 335897)) (node (lf 3825606697) (lf 927853678659469340) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 8855401037858544992332) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 999889286625263628) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574581174406) (lf 1089564) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1080961229026295952) (lf 112160789856286) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353741) (lf 138553901154406) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 9529966606) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 918833288956182580) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 15301640236) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1022408384944848918) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 990879889018322966) (lf 1024123) (lf 1024123))) (node (node (lf 122606352326799) (lf 17046683655) (lf 122606352326799) (lf 122606352326799)) (node (lf 13758931139) (lf 9371864822732938641460) (lf 13758931139) (lf 13758931139)) (node (lf 843875) (lf 1130511271226540092) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 103364830920736) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384601) (lf 3408231) (lf 120959567183934) (lf 1384601)) (node (lf 12550791339) (lf 1008923970718318620) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 123159127523406) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 972854491232059404) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 1008893186875850782) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 990876590349172756) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 1008908580038639674) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486450842) (lf 8264952088618760306734) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885001) (lf 124809469181978) (lf 16711885001) (lf 16711885001)) (node (lf 1139548160517701820) (lf 114359276273686) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 87046200935750735069642768) (lf 1144052852743716988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486189767) (lf 126455917625396) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 124809469542470) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457327) (lf 118757993938976) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3195197) (lf 14899511332) (lf 1204359)) (node (lf 1351717) (lf 126450682658844) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 113262180548666) (lf 14564270279) (lf 14564270279)) (node (lf 16711999657) (lf 639588117061419020) (lf 16711999657) (lf 16711999657))) (node (node (lf 1155085) (lf 3408249) (lf 14899789894) (lf 1155085)) (node (lf 26941189316623) (lf 1135032458745249820) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 131955757547606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 999881590177972238) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 123154362794028) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1008905279020367916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854576788) (lf 1022425976460066828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523817079) (lf 101165002326036) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 1117005966346223694) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551150198964) (lf 8855401021365870575662) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144037465621446862) (lf 1022413883442593828) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211529) (lf 7674692296060883664922) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3457357) (lf 107763951239216) (lf 1351813)) (node (lf 15503532199) (lf 1116991671687872540) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 9298239979323086733370) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 7969687071156861091852) (lf 892971) (lf 892971))) (node (node (lf 81605370723245044590043142) (lf 3408255) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1071952929991475342) (lf 8855220868584682405918) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 101553901350691461164236816) (lf 125359358771296) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194289) (lf 999890386271125518) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517438318590189256710) (lf 963865986829303854) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279119897) (lf 1135019264605519916) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976631447) (lf 1022413882368851988) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 18144022421519) (lf 15033491552) (lf 18144022421519) (lf 18144022421519)) (node (lf 103366442483872) (lf 9298276001523035996206) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179297) (lf 124806381420592) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178773) (lf 90170691190816) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1106053) (lf 3375457) (lf 120958896029756) (lf 1106053)) (node (lf 1384615) (lf 1080976068271767580) (lf 1384615) (lf 1384615)) (node (lf 121510062301325) (lf 136353133035596) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 999895883695128588) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 138547391594524) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 113260301500446) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353681) (lf 139654083887216) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 999913476015652878) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 12080701492) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 17046683692) (lf 16711622825) (lf 16711622825)) (node (lf 12691792317210438467608) (lf 124809334931478) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 90170020102166) (lf 2089211) (lf 2089211))) (node (node (lf 122606218043535) (lf 1080987064931844192) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840344261) (lf 8486430114392524308532) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 1130522266342981692) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 120957016981536) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138699) (lf 3359083) (lf 13959299134) (lf 1138699)) (node (lf 837765199679471754) (lf 1144031961552699420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300559) (lf 136353267253326) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 999906878811570188) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 1116979577932939294) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 9298167906335885885470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832787653) (lf 9372081021903331885156) (lf 14832787653) (lf 14832787653)) (node (lf 8121131109) (lf 6936696429023057936404) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 1135009369739460666) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 9150593986187843141784) (lf 1022407286104293408) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529086) (lf 6936696432321592819738) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123705863954585) (lf 810734797835190300) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044291) (lf 139650057355316) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 124809469624400) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 91270471270436) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548871) (lf 3178809) (lf 101166076067876) (lf 548871)) (node (lf 15100813457) (lf 1008893184392282140) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 9150666023434607001652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781927) (lf 124809469689944) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812062219) (lf 3285391) (lf 108864805060676) (lf 1812062219)) (node (lf 33538393350157) (lf 16643981340) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945487) (lf 9371954909019137376334) (lf 122609573945487) (lf 122609573945487)) (node (lf 1957999) (lf 999917873928011788) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 95666571690028) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 9298239963929923944478) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449541) (lf 9372081032898448162936) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 87970862596116) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1080976069681348684) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 9298077843139431333934) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 1130506871300915232) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678942) (lf 999887088541499418) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597579) (lf 3547567) (lf 990895283255083046) (lf 1597579)) (node (lf 125906229436579) (lf 810743593928343580) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 8855401027962940342330) (lf 14564335817) (lf 14564335817)) (node (lf 16711983273) (lf 5903624713299868942348) (lf 16711983273) (lf 16711983273))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 122060556402776) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 1144046255204073500) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 8486511197877514797142) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 84671925010446) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 138547391594540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577405095) (lf 927843783054671916) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419007622332438) (lf 138003608600588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798679) (lf 882786895388983316) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537051025421) (lf 1144027564110495822) (lf 33537051025421) (lf 33537051025421)) (node (lf 1432179320012783646) (lf 131953073193006) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1144036915261587614) (lf 124809469263908) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178765) (lf 120956614328346) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3457359) (lf 14899609648) (lf 581639)) (node (lf 8486285992611741450374) (lf 12482723868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 113263388508236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 7674566187574735667212) (lf 1941731) (lf 1941731))) (node (node (lf 96217938911371) (lf 2953019397) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215841098488869093392) (lf 9150395795362336374814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573321) (lf 139653010145376) (lf 123709085573321) (lf 123709085573321)) (node (lf 16174948529) (lf 96766553096206) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893331) (lf 1080959577006932014) (lf 10268893331) (lf 10268893331)) (node (lf 11511308765289616048152) (lf 14362001452) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804116066455) (lf 124809469132820) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 14899380244) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636696870927) (lf 16107233392) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 8855274923874838855732) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 15235153968) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 7969822190140798730272) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3514795) (lf 114361826410556) (lf 1187973)) (node (lf 1450153) (lf 13825064988) (lf 1450153) (lf 1450153)) (node (lf 130306960629901) (lf 9150611993433217990732) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389533805) (lf 7674692288364302270476) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 918821194328277022) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 9298086841542593069086) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906933904) (lf 9371972933313251541088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1080990361923141676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 1022420479841370138) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756220) (lf 103364159832086) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 999887088878010510) (lf 1117018060839911524) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 56630687899719) (lf 117659824472116) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 15235530814) (lf 15906676933) (lf 15906676933)) (node (lf 3260711) (lf 999906880153747488) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 107763145932836) (lf 286739)) (node (lf 3422871587) (lf 1144001175226662940) (lf 3422871587) (lf 3422871587)) (node (lf 5436416071) (lf 9372080995515052818484) (lf 5436416071) (lf 5436416071)) (node (lf 16175128805) (lf 16846143708) (lf 16175128805) (lf 16175128805))) (node (node (lf 13624254603) (lf 3457393) (lf 14765555780) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1035951066443415580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606491847) (lf 9298239990318203011150) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584210991) (lf 14899314700) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 112159112134700) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 11677319212) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832672917) (lf 1022407284762116108) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 91269397528596) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776331) (lf 1144026464464650316) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570810909) (lf 8486430111093989425198) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 124809335013408) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678942) (lf 90170288537626) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 14899527718) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1135002771930857500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302231115) (lf 126456320278586) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664420122792) (lf 7231790286609372577804) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 112159649513604) (lf 3416479) (lf 112159649513604) (lf 112159649513604)) (node (lf 131403519221903) (lf 810734797835304990) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 8855464093750886432854) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 990879888481452046) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 810743599498428462) (lf 99516071190675) (lf 99516071190675)) (node (lf 101167016493206) (lf 1116994970222805036) (lf 101167016493206) (lf 101167016493206)) (node (lf 122610110881991) (lf 1022420479036063758) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 122055723302932) (lf 2040055) (lf 2040055))) (node (node (lf 33537050976269) (lf 1026938371710943318) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685025441) (lf 8855446057362144362542) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769312) (lf 1022420480646676518) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326221) (lf 107762474844186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3342673) (lf 990906279579484216) (lf 1630343)) (node (lf 3825541159) (lf 1116994970222805020) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 9371873843126332932172) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 87970325725196) (lf 1958115) (lf 1958115))) (node (node (lf 6420178585566483398790) (lf 98965106622492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 8855274911780210950174) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595473) (lf 139653278580836) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 891790796243058702) (lf 958515) (lf 958515))) (node (node (lf 14429659287) (lf 1135002772669693998) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 1135024762163740716) (lf 1515673) (lf 1515673)) (node (lf 9076770979996205891734) (lf 1022401787874983958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16711884985) (lf 6789122477532624715798) (lf 16711884985) (lf 16711884985))) (node (node (lf 122606352326811) (lf 16912539772) (lf 122606352326811) (lf 122606352326811)) (node (lf 55530505183301) (lf 112162266251316) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976446263456) (lf 15235219512) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277079) (lf 7969840204539308245024) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3457381) (lf 14765490236) (lf 1253521)) (node (lf 3959791659) (lf 1080977167783411740) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 9372026965513663807564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 103363488743436) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 963857190736281630) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 125354929586206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 9298240000213807661152) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 5903651739295679725588) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 918836587625283642) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1144052852273938476) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272265) (lf 1022435873004388378) (lf 15101272265) (lf 15101272265)) (node (lf 1139548161054703836) (lf 999906879482658838) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 53328528793617) (lf 1135039056419192944) (lf 53328528793617) (lf 53328528793617)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 2056254) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 999913477223612448) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 114360215797796) (lf 1204357)) (node (lf 11476983971) (lf 113254932512796) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 8412634134196832010298) (lf 5973352521) (lf 5973352521)) (node (lf 16175128777) (lf 2056414) (lf 16175128777) (lf 16175128777))) (node (node (lf 11476885643) (lf 3473779) (lf 118760544075846) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 1035953265466703900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 123159664394326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735087) (lf 5903633721598635327502) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1089580) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 927840484519739436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691476) (lf 1022420478901846028) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 102265185853578) (lf 1035941173053407310) (lf 102265185853578) (lf 102265185853578)) (node (lf 16980091067) (lf 117659421818926) (lf 16980091067) (lf 16980091067)) (node (lf 122609976598687) (lf 10738229280) (lf 122609976598687) (lf 122609976598687)) (node (lf 3514795) (lf 999900282681229338) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3342663) (lf 120958090723376) (lf 565253)) (node (lf 10847144907794660253702) (lf 12080021532) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893198019) (lf 139650460008506) (lf 13893198019) (lf 13893198019)) (node (lf 1117024664285675688) (lf 82472767504396) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 81604190059559036492267526) (lf 3539325) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 1134993975837818910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 9372026971011221946454) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 90169483231246) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 963865983540641797) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135252279607446) (lf 1008918473160097836) (lf 135252279607446) (lf 135252279607446)) (node (lf 119311441649815) (lf 16845488142) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 18144022454295) (lf 1135024762768031830) (lf 18144022454295) (lf 18144022454295)) (node (lf 12617973920) (lf 9298194936729743179822) (lf 12617973920) (lf 12617973920)) (node (lf 123710025212113) (lf 1022431475763118118) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 14765211674) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3227993) (lf 122060556140600) (lf 598041)) (node (lf 11342766245) (lf 13690830876) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 90169349013516) (lf 1859787) (lf 1859787))) (node (node (lf 7600842271574514024582) (lf 1105948) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 139653412798566) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 107761669537806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 927840488210939956) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 16107044908) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040507) (lf 999887088273063958) (lf 1040507) (lf 1040507))) (node (node (lf 87421577519247) (lf 17046757502) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840311491) (lf 113261777895476) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1022425979681292348) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 882793492458749984) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3424615) (lf 122059078811710) (lf 1646745)) (node (lf 11745452171) (lf 1035945568885194780) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 125358150811726) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 120955674804236) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 1035914784774340638) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 138549069316126) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836819) (lf 9298240002412830916708) (lf 14832836819) (lf 14832836819)) (node (lf 9224480056518695862450) (lf 999883789603913748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 1026922978548154426) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486385306) (lf 7527109347266800336942) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711884953) (lf 138003608715290) (lf 16711884953) (lf 16711884953)) (node (lf 9335178535360133824700) (lf 118757322850326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625756950164884619280) (lf 1144052852877934716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023060679) (lf 131953475846196) (lf 127008023060679) (lf 127008023060679)) (node (lf 65427854647335) (lf 15235334214) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178801) (lf 122060555943968) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3162431) (lf 990888686185218086) (lf 1335431)) (node (lf 55528357437477) (lf 131948911886364) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646791) (lf 8265069188806141919290) (lf 1646791) (lf 1646791)) (node (lf 16712081637) (lf 7674485122781442850828) (lf 16712081637) (lf 16712081637))) (node (node (lf 24740957921293) (lf 3424633) (lf 118761215164496) (lf 24740957921293)) (node (lf 34637904994319) (lf 1117019159478976540) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 136353804124246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 82472901722126) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 125353251864620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1080962874132037676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 7674692292762348781588) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 1135020364721520718) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576082975) (lf 9150548926545760272430) (lf 34638576082975) (lf 34638576082975)) (node (lf 1008928926440472734) (lf 1022420480512458788) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227913) (lf 7969840201240773361690) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3490125) (lf 108863462883376) (lf 1613957)) (node (lf 11745419427) (lf 1135006070465789980) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 9372026955618059157562) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 990876589812301836) (lf 909355) (lf 909355))) (node (node (lf 81605370723245044522893318) (lf 3441023) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 126458870415456) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 91268994875406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777027746147745798) (lf 11678031918) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423310975000) (lf 1144026463994478636) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 118211661586583) (lf 1022420479438716948) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264583256) (lf 999917874464882708) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 34636831121431) (lf 15301910628) (lf 34636831121431) (lf 34636831121431)) (node (lf 1597507) (lf 7527109350565335220276) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1022425978875985968) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 91270202834976) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3408225) (lf 12616974396) (lf 1187975)) (node (lf 11879653541) (lf 1117004865827602460) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 138552156323916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 96766418878476) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 86870478651422) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 8265069173412979130398) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966728) (lf 138555109113976) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007251) (lf 114358739402766) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 1080987063388209196) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 124809469149206) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 999895884366217238) (lf 2056379) (lf 2056379))) (node (node (lf 720663361889681550) (lf 1135030260326170720) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15369576645) (lf 8855364995867386429492) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 138003474776124) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 122056528609312) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006739467) (lf 3391851) (lf 120960775290942) (lf 1006739467)) (node (lf 26941055131685) (lf 15033171996) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609573945543) (lf 138552290541646) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484325) (lf 107761535320076) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 1116979578067157022) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593222676) (lf 9371954882630858309662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832787605) (lf 9298240003512342544486) (lf 14832787605) (lf 14832787605)) (node (lf 8121131061) (lf 7674566191972782178324) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 927853682484691020) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 7600977388355065577518) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 1022408385615937568) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884832141374) (lf 720660606935629850) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805829777) (lf 837756396002066460) (lf 10805829777) (lf 10805829777)) (node (lf 127008023109831) (lf 8412724202890844700724) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 13959454800) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 990888686051000356) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155659) (lf 3211577) (lf 103365099356196) (lf 155659)) (node (lf 1008894837821472912) (lf 1080950779503951900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 15235481688) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3375473) (lf 114362363281476) (lf 9597722763)) (node (lf 59926672416781) (lf 16912449564) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609439695047) (lf 8855464089352839921742) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 118756651761676) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 98964972404780) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 9372026940224896368670) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 1022398488668962828) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 7231862348601457147924) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 1080976069815566412) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 9371864819434403758126) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162959) (lf 1022425977802244128) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204511772910) (lf 87971265249306) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1335443) (lf 3195205) (lf 103365233573926) (lf 1335443)) (node (lf 810740302977712260) (lf 927837185984806940) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1712329) (lf 9150548933142830039098) (lf 1712329) (lf 1712329)) (node (lf 16712081609) (lf 6051198665889813790732) (lf 16712081609) (lf 16712081609))) (node (node (lf 112709673787531) (lf 3219847) (lf 14765719640) (lf 112709673787531)) (node (lf 97318524510351) (lf 1135043453861691420) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412361) (lf 8855446079352376918102) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 6493974567954688507918) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182728842672787832836) (lf 138547525812268) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577405079) (lf 12482723884) (lf 16577405079) (lf 16577405079)) (node (lf 122610110882003) (lf 9396051980) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114800375) (lf 936830091722735636) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 14362001413) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964701214) (lf 136351119769646) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1843297) (lf 15235055652) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 122056125956122) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3490127) (lf 103366441533496) (lf 1171591)) (node (lf 1384489) (lf 1008908577555300380) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 8412643151291691417676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056429) (lf 7969714092754625363980) (lf 2056429) (lf 2056429))) (node (node (lf 113810124955787) (lf 8925839388) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124826914795094032) (lf 9297969747952281223198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595529) (lf 131956697071716) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919390896) (lf 101164599672846) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118207768879251) (lf 1116988374025961518) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 1008923970718318636) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061571270) (lf 138003608666132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114393) (lf 693636810148102166) (lf 16712114393) (lf 16712114393))) (node (node (lf 34636696838159) (lf 16644087928) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 9297996781644673400884) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 16845766704) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162391) (lf 999900283083882528) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3375461) (lf 990910677894496316) (lf 1253509)) (node (lf 1515689) (lf 1008919572671741980) (lf 1515689) (lf 1515689)) (node (lf 8707854109071898132676) (lf 9298185946023162839116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 7969840193544191967244) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 918821194462494750) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 117658348077086) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 8855473106447699329120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023603) (lf 6789077440436839301140) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 1135006071204577332) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1135033558256893996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 1130506870898262042) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065690684) (lf 120956345892886) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 999886538786652302) (lf 1135032459349426276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 56630151012419) (lf 8265105214304626065460) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676901) (lf 16846143550) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 107762877497376) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 999907979933827108) (lf 548883)) (node (lf 11208532131) (lf 98959536521244) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 7600977394952135344186) (lf 5973286983) (lf 5973286983)) (node (lf 16711999717) (lf 1859804) (lf 16711999717) (lf 16711999717))) (node (node (lf 10403045515) (lf 3482023) (lf 14899773508) (lf 10403045515)) (node (lf 90673421184014633310388236) (lf 1080987063388209180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609439662223) (lf 9372026966613175435342) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 990873291411587086) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 112159246352428) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1080959575597105196) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482261) (lf 1022408384273760268) (lf 16443482261) (lf 16443482261)) (node (lf 2072821) (lf 990888684977258516) (lf 2072821) (lf 2072821))) (node (node (lf 837756402512576650) (lf 963883578881130574) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570745373) (lf 8855364992568851546158) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025097375) (lf 138003474546720) (lf 123710025097375) (lf 123710025097375)) (node (lf 3195139) (lf 990888685379911706) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3162439) (lf 990893084902883376) (lf 106501)) (node (lf 1026919682362613892) (lf 837768490630152220) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893214411) (lf 131953878499386) (lf 13893214411) (lf 13893214411)) (node (lf 1080990369708572840) (lf 990873291277369356) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 112159850864772) (lf 3441021) (lf 112159850864772) (lf 112159850864772)) (node (lf 96218744414351) (lf 837756396002181150) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 9150611998930776129622) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171728) (lf 999887087736193038) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10268876947) (lf 918829990421299246) (lf 10268876947) (lf 10268876947)) (node (lf 135252279705766) (lf 1135009369000722476) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804653084887) (lf 1022425976594284558) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 9932619796) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478020867438799962124) (lf 1035945570965700694) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12416589985) (lf 9298167915131978907694) (lf 12416589985) (lf 12416589985)) (node (lf 193520556703776) (lf 1130506871703568422) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162383) (lf 114359544709146) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3424599) (lf 999913478834225208) (lf 204817)) (node (lf 3288670245) (lf 1135009369000722460) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 117661435084876) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 6936714439023520940044) (lf 2056431) (lf 2056431))) (node (node (lf 7600770206283894702214) (lf 102263507337244) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 9297996769550045495326) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 131956831289446) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 120955809021966) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 1144009971924451374) (lf 10671546515) (lf 10671546515)) (node (lf 2039993) (lf 1144031961552699436) (lf 2039993) (lf 2039993)) (node (lf 9076798002144061472918) (lf 1022405086409916438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 720658407912374294) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521357582479) (lf 17046683653) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953832472922519257092) (lf 8265060178308352278580) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013430876934635680) (lf 16845832248) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293463) (lf 990895282852429856) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384593) (lf 3539301) (lf 14899707964) (lf 1384593)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 117661569302606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 882782497342472204) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 10604290078) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 126454441230366) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 9372026976508780085344) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 6936669407425293664276) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 12483338298) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 7527082325669036064814) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950553) (lf 124809334964250) (lf 16711950553) (lf 16711950553)) (node (lf 1139548161054703804) (lf 107762206408726) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 53328528777233) (lf 1135043454465704056) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821732469624815622) (lf 123157382692916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 15235317828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 114359947362336) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 122060555976740) (lf 1335429)) (node (lf 12013887651) (lf 360476) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 8855355991966666555450) (lf 13490512069) (lf 13490512069)) (node (lf 16175128745) (lf 5903597691702104670220) (lf 16175128745) (lf 16175128745))) (node (node (lf 13624369291) (lf 3252619) (lf 122060556255302) (lf 13624369291)) (node (lf 1433647) (lf 1080989262411497500) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 125358687682646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 675618013592076302) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 1105964) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 963869282075574316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070428668052) (lf 1130506869958737932) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007221) (lf 990893083023835156) (lf 2007221) (lf 2007221))) (node (node (lf 102264984453258) (lf 1080977169192976462) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 8265105211006091182126) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 15235022880) (lf 140202699579551) (lf 140202699579551)) (node (lf 3383707) (lf 101165404979226) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3375437) (lf 11811668016) (lf 1155205)) (node (lf 96218610196643) (lf 1008905279020367900) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893197963) (lf 8855446063959214129210) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 5903651734897633214476) (lf 909421) (lf 909421))) (node (node (lf 81605370651179753903570950) (lf 3359103) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071953480082866318) (lf 6641611579735509680158) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 101553310987325458780586000) (lf 9298276023513268551766) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 7305658328797149446158) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 963865986695086126) (lf 1237015) (lf 1237015)) (node (lf 135251876954262) (lf 1080976068271767596) (lf 135251876954262) (lf 135251876954262)) (node (lf 135804250415255) (lf 1022401787740766228) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 990906277163565076) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454287) (lf 1144031962157006934) (lf 18144022454287) (lf 18144022454287)) (node (lf 12617908384) (lf 9298239972726016966702) (lf 12617908384) (lf 12617908384)) (node (lf 123710025212065) (lf 15235072038) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293455) (lf 14899429402) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598057) (lf 3277145) (lf 14765457464) (lf 598057)) (node (lf 11879653543) (lf 1008918473160097820) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 125358016593996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 7674638245168773726220) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 123154228576284) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 8855355976573503766558) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 136355548954736) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 999907978457432078) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 963869285229969460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614280873) (lf 16643981356) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769431) (lf 1022413882503069718) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 87970996813846) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076311) (lf 1026943869269082208) (lf 122606218076311) (lf 122606218076311)) (node (lf 15369543875) (lf 8265069185507607035956) (lf 15369543875) (lf 15369543875)) (node (lf 1892579) (lf 1022431477239513148) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 936836688792502304) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646761) (lf 3457383) (lf 120960238354494) (lf 1646761)) (node (lf 12550758563) (lf 1117010363385823260) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 126457662455886) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177957) (lf 122055186432012) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 1080950780913909790) (lf 11879456909) (lf 11879456909)) (node (lf 93089501971846011145191444) (lf 139648580960286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564352197) (lf 9372026978707803340900) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 1080966174076698682) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 7896044228741662457902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 15234973722) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 14765178902) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164750401552) (lf 86864371630108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 136351522422836) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219142) (lf 16845946950) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244337) (lf 14765260832) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 999895885439959078) (lf 1597575)) (node (lf 55528894341157) (lf 136347495268380) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 8855364999165921312826) (lf 14027399365) (lf 14027399365)) (node (lf 16175112393) (lf 990869992742436876) (lf 16175112393) (lf 16175112393))) (node (node (lf 42334217805837) (lf 3449251) (lf 122060556337232) (lf 42334217805837)) (node (lf 34637770711055) (lf 1135033558256893980) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 138552827412566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 693632412101591054) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 126452763508780) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1135006070465789996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1022435872064864268) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 990895282047123476) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477275) (lf 1135020364855738446) (lf 33537319477275) (lf 33537319477275)) (node (lf 69823216705583) (lf 9371909855430677545006) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621446814) (lf 1022424878559035428) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260681) (lf 990895282449776666) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3359055) (lf 114361021104176) (lf 122887)) (node (lf 127005338427555) (lf 1144013269854748700) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 9298276008120105762874) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 84671790792716) (lf 614443) (lf 614443))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365801) (lf 98966650126366) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573325) (lf 131956428636256) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177937) (lf 7674638246268285353998) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777031044749778950) (lf 11678048302) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1405189058262892568) (lf 13825065004) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 135804653068487) (lf 1022431474555158548) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583224) (lf 118757188632596) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 34636831121423) (lf 15301927012) (lf 34636831121423) (lf 34636831121423)) (node (lf 4765294659) (lf 7896044232040197341236) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1022431476434206768) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227925) (lf 7674638256163890004000) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3440993) (lf 107764756545596) (lf 1253511)) (node (lf 12416524453) (lf 1135019264605519900) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 139651667968076) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023323630321834) (lf 990893082486964236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 783713205641134110) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 8486430102297896402974) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 139654620758136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007219) (lf 122060555796494) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 1035926879268028468) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1135030259721961516) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 15234940950) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072701) (lf 96767089967126) (lf 2072701) (lf 2072701))) (node (node (lf 8191075032088930599054) (lf 1135030260460388448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369609413) (lf 9150512901047276126260) (lf 15369609413) (lf 15369609413)) (node (lf 13134604257418382426180) (lf 124809469460540) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195173) (lf 10737926176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3441003) (lf 14496235582) (lf 1812045835)) (node (lf 24741897609229) (lf 15301640220) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 139651802185806) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 108861046964236) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1134993976576671774) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 8855464062964560855070) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836805) (lf 9372026979807314968678) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 7969714097152671875092) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 963882479369502796) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 112161863598126) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 1022413883174158368) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884832075838) (lf 7674566195271317061658) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 123705863954577) (lf 918821190502694940) (lf 123705863954577) (lf 123705863954577)) (node (lf 7896134315035445444742) (lf 8486511179185817124916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 15235416144) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 96768029491236) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p41019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4864363834f242d44e640487f68f4f44e43d3522989b601e290bc6e10db21d3c37686e1245248ac90b8078a45703f41dc52298dda1b84913c04900960cda449c89f11261b523fec8ad0ff9489644b8854a4471f5c3d7c8a50f5d488642a921f912e1f6a90cd2190dc21b6490ec34f0e9d486e45387a6a4331b84376874d2422189c3a686ed0dc247fc90bc175066148560bf921381f601e2908c04900960cca907c3850702241a906c0fd00f1482e2ba874e937f26fc4de8078a41321dc400479f80b21e7c42b5207a40e1e7225dc41502d616a42af84bb10aa481e44b884aa40b011c15d520381e601e2900c18100f106562b2854a832706540108192a3ff0b441678078a3fb1a7c15b451b866e0cbc089817302ad144e28986dd0a3547ee0f585aea3f30f1c1e08510a2031d6c88051f78eb61cbc3508786a29b1d648a651f58c96191c32191c5a38a1e1a427c89f109d210634584a50c82210423b484790ca211a8f9c0ff00f147c6412881890ef223c43b51ef8b221e2a8f6c6470c861ccc3c348b7916e203c3bdc7550ef61b441b251eba1ea22a28f4c6b123cf0af4159483990724796456885c907f22e441f51478ba6451a8f1c7210d1e1de28f0c0f1019d477e1399178a3bb0fa42fb51db8dbe0b9c28883d30059467e139919e8edf19e43b750ef8cea027c87751d98a820cda8ebc2e1229d47562608498a3a710bc23351d1884601e28e7c7dd239b1e7c02c4809912e20228e5c2610c6521f60598ee2908321f44568840901b216440651ab8ac246aa8e4c6070c61471e0a480788f2f1e5c3f451c58dce0dc28e1c6890ef146fe2bf91bea3831a7c36351bf872a1dc2440c8810c811dc63ae870f0ee11e163988784a37b0fa484d47918f2222aa8ddc4a50d6946e61709156a36f1e5c4548762a36b1d741398374a36709cc32f51b1a302197a8d7c0cb093546b61ef8466a35713ac2a551a98dbe1bcc28a477f8eaa1dfa8d3c07100ea081a431c3fd215d1e563ca8862a17f1d7485f51a5822606428d1c279031a45e28d0c70f0a29467e1ca90cea33b194c85650b78eba42da8b2c67322c9466e27684ef005946660aa81e0a15b1d7485651978e72055419b4237846e0aea2a7c1550a93153c3728548a32b10dc21a802ca3271d543b0915523231d54390868f0ef517ee2e985faa31f175c35183fd0e6a182a8c1c679230546362eb85db0489460e3ae83952305462e85a8778a313080c1a683b490f71e5c43d8640a30f190445488b910f5461616683b6a3071c3c3b743798eba0de28c0c433086200b28bfc029032145f68a888bca2f717642ed802ca2f31d741708378a2ef1c8c3bc483b911e20ea8bac669094a10b404f8444a2e71ac48b8c8ab115a22228b7d0b1110d45b6344916b8eaa1dea8b4c67f0cbd459e7ef8f2f034e39e28b2c76722c722a48acc79722b14586065915f84e60ada8aec8bd0ef1456e16086b4a2b322dc3bc51578e7205541985155a29222da8a9c6f30aa1454644f8874854309ac16082a0a16742cc320514787d217ea3c0c781228e0a828a7c6530c9e0dc23bcc7550ef11e4e3aa8792a29b15fc387876ca29712a42d5479390ea1e4c45e8778a29322e445447f3911e1fca8a3c7f3111e22fa8a2c0d501a600840368156a2870d0c02c880b0f3f22143cf514185ca1bd408b8330a27f0f04200513d809618041558244863f00ec12a820f04550c5618a86df063d44ee3de9139914e1f6289bc0e103e144d6088810f0de944ce39c815681531a7c05780a90cf6023413a865ea2630b64198512f80720b641728134a15f1cdc857447f883211fc270512d8a4e14bc37a512b807205e403c5129841e08a2893c7170631449602683c5085e0ffa891c67f0cf618ba890c487078a0ffa88fc4170832119a88ec6a3085e197a88dc04b04b201e288cc10d0269445e129833ca22b04340bc8134a22714fc29c86f4a223106423e84e4a21f013420e8078a21b046c0c8510b8bae1d6c39786f4a21300dc0545107875e40da3efc8a70fbd00060058003000201641f58799105f229441751058eb61c9c8805103899e01e2880c6a90f0d43fe3ac867d0e1a1dba87ec35b06ba01e287dc34f076943e621380788c7f1d541d090df21921e02223d0c50c7e111a87bc6ab093d43d645c880ea1e707e40a481e489c743642d544dd89ba01c427150f182aa079a877c4a3085a1112876c3f70059431633a90c4a1d71d541cf869504de1dfc8648368a1d31c3c87445e38ba21c0c33785e2a1d30b8485ec75d072a42f43b750e782aa152a872c2db0639438e3e588970f65438639c86f4a1bf1d541d08187070609b41b450dd86aa0c6286dc2e10de94366858885aa1af0b6c1b850d58eb21dc2869c5d507be17ba868c7010ce60e2c3b150cf8eba0b841b850cd8e121d3a865c75521950d9e3aa8366a1971df43bf86c90c6e1d8a863c755030e0d9e863879711521d9436486cd0efa0d9c864c8bb102322b440850c78eaa203c45b83670da21df2862c09f0525430e16b8364a1831d643b750bf85c209cc1b850bd8c960dc22f1c21f0bc542ee25185aaa173108c31948498f5e229442450b785c20dca85ac641117642ce456887c8f171d6c3c550b1917222da857c5d70d4a090c3054407878a101a856c7330f1918b621683e908ed18ae31580770c59) (q (ReplayFast.packedGroup 6 0x5060208140827f010409f4139808204e2094c031025102d601f80b4817300fc05c40b7807e02da05ec03f017902ee01f80ba8467010c119412b806204aa11ac0430469049e018812687db01141f643ef808a0fba1f5c04507d51df63aa877c8bf3174c2fc47eb915a1faa432c8ad10d120ce45c88709057221441547e5910a1f923d5c8850f551ed644287b4905322144194825912e20a23f1c8970fc51f2e44b87ca8f7f225c3df4803904a200a3f8c8250fe120f6432883c8fab21943ea486b911e220242cc88f1119213644f889c8fff227c3ff482d913e21aa411c823105920d6411884c904f208c41a482190b220823fcc8590ff11f9e42c87e68023229c008481d914e209a40dc8a710351f86452881c8f4722943f046d5912a1b52320c8830c811e8643f864080b31e8c02c479b8f4201623ccc79b00b11e3e3cc805880231e3c00843658eae0d921b5c75706d51d863a987608ecf1d4c3b345e18ba21782947c04d251d4a36023928ca4ef176493b525f8eb6497a921c75b2485478602391e0a4e3130493849698cf625a28dbc67b236d1b663ac86d88edf1d643b750ad8d5242b23c2c75b0f0944ce0249132a27b095c89e52a781ee442289fc04d227d45863559160a54b1a4c8bb50d78eba435a890c04d224144a612a9128a22b00e488a511980724462951c089221109160258244880701342014401809a10021ffc04d07fd10160268404880f013420347898eb61e223c3c75b0f0d1e363ad878c845300ec11440ad806e02b210cc5db04310f262ec83c8826b00e409a40d1808e034206ac04701a9182e2eb860a82af01240ab40d3808e034a066c0470199033e02380ce815700dc05540af806e02ba113c03b044d08be01d822e845700ec115422d807608b21f0c03d07c10dc63ae837086e71d741b943758eba0dd21bbc75d06ed43463a990d08bdf17542f747758eb21dd23b9c7590ee51db63ac876c88f7011c23d52878ea64a1a8c6c04b23194a8614282811ca94a7e20684b8a53b033404880938126197a94dc4030bb20f1c37a52998dea047494952978cae09e413b86f509e313c4279802ca52b3f4c83285a920d14a4e32b8655013245ea948c68f0bf111ee079847b25194a3e1e28400a51b024c067528b8cde087c146528985c2465a943c75519c14a160268548a4171c2490550e78b16439a815ced3053640aa941cf91033a3972940cf1b03363e5a93fc72b0e1249f62b2874ea4f71a543478bb4a4f313ac28b5277883610841e452398aee48e293ac19b034e38f2939c17502e61d3a938c69d085e126a937d227004e044c1228336a4db3d040d38e889f733ee478182f31f8d41d6768907908ea41d2933c5cf039a171a930cf831ea6070475652578032006c0c849698d3a1304363486d8d3a1334363405ba48a016a40cc819104a495a400c75310d9016e02d801300ca019c40082cd0d3e1b1c4b491e5869e49624b4c2cd0d3e09cc15b82e10e5a0d3c8bc83310772072410384c9019d200692286d91002498430e926724be4794495895d12a225a433586ff04de492a935c72d242d492e1cf924aa3cb2004930926723c949661cd83b2a3cb0d3c1cd92588fdf223c3f7828c91574794455526984020ee2933d20f12a20e2c484524b8d2a22de3a988b6a28705948a1480f807200f492547978f2e203a930c05b00d2005c93052658ba2219c2f052638dfe19ac3b1c7530ec5498639682e1242e184c122525f8e4e490a92ec9f31ddd496e44787eea4b300e401d924fa00e3c8c1799046a49715bc28951b7806e00f42698470a29306846b150c38d3a132424e47658ea61d927eac26f21853dee78281a11c993c967828e4d03423e1a737c69d09921b1a721c21f1ffd22de3b19149116d211644788449c733c947ea81a71cdd27ce4a58e4303423dea4a5c19b034e38e2436d1b7101d200630989e90c3a279c4a5869f124a0b3488289f3249e492c34787210eaa19bc2e887030bc2219c435886d1172227c447880f10e21fb440085f904620acc134827312f20b5c1be925a9297492c1a7872d129601a402d8613002e091492c861d13ce1744381832f05aa0b844bc875704de2494337837d0bc2219c435886d1172227c447880f0fda200492dc36b05260bec0d088daa4b318744f3872d069e0cbc16c8965043e249292bc8c3232149561668874a4a70be4928c86d111e2002927c21f24954936435889f0fd9492e4b292458e164912924c6530d8d491601c803b05b24912923c2730575490e34d8786a42f0d3c1974875869e0ee2421c875113e210a3a8c2e1065d1b6690b86d90d8a1d424c6c5650a8d1d4648a803700761d424c1c88f10d91d466e38da9050634aa36cd217007200dc01d803d0c261d6c3a886ed0dd619643ae86d908d6272c28b874d0636490c4c6898312d62434390868f241e4592921c037007a490a922c34f0635490e7008df1087e34aa903c7dd03e9215634785f68f3b225c3ce8058897312e49038058909721ac44f88ae8abf12e4425889710aa157a920c17300f148fe296853503c948f690a92130e9d48ee42887c7914a1f1a91cc57900f1484e0be9212932314844c8523783e6487e90f87caa46b214c3dec8a70f7948ce1c08b28a4632c841c08b30a45f215444b922d8fb607da90cc1050275485e31486270c9e) (ReplayFast.packedGroup 6 0x2ba9eac0ef01a54f4e35182410c154f463de87c8a7631a8c32f5393811206429c5c08f03212d8e07680ae81372d8c2bf8b6301364e2a5b1c09b19b606cc1708b630b6616dc9c988a921624ec464d872327422e94139917923c6333c39b82430a354f3e34a916aa763161c39c8c790d264f3c5d291e30ef2333c38d824327614f3e34983a30efd4ec64388cd696c733640d9809b19b6167c2d08b63270222a466b90b10e36478c3be8ccf07464f3a754c1c11d514dce388839705b643043258376813747d404d81b30b6e16242c68c7919b24e5c9e88bf510e62d548fdc79121a130162518c52835f0b84198409b83664ec42758cd915064dcc65f81eb0b0a1ccc170875d27564eb460281850c86194432688b30dea1f543ca91fb0a1606bc250809aa7a3326c170873327564eb48fb851b0d0a333c1188725228d4f3e1fe90af17494f3613991010dce0de29c9ccd927264dfc66b93cb8df21d92602c75d0e6233645419381180a4dcc3b253ab85c24eac9d653c986e60dd437386530f0d4f1e1398378a78347349e053c58d2a2eb29e1c71b0ef94f0642b855ca77f4a5c1b853bd8e5a1c2a9ddc243066d4ee63388766a76f044c0ab53b5914a09140118190a5930d24964409b813611aa9d9cc1f0946305a9d8c59d275f1a9c9d6c7330f0d4eae3298378a753086c1e585eea6eb1c6c9ba53a78e2e1bd23c0c6950f014e2e0d985a10b3e0e5487f82e106e60dc496d864b04f2430436e87050e724e2c0c8834b022622941fe854d274b10a431a53a3843e1c0c2f053a187461df29ccc3a327314e7e1a3939d85b2449a9cdc38111054e6634a877ea5930b649645397868e4e561c983b4a7270dec1da8347269a28748688a38a6ff1cb49bf4b6385c21ce4913875d270230145b15383868e0ed29aad3552706292a9a7c711218147d61ca934f23ea43029c8c73322014e3e1a787050e9d4e3638e8892a7170cc41da83b3029a4e2607d8206a70f1c441cc90c0a70b0b8c1225383870e0e0451c5381869e49fa679c7150de90be610f82f8980b0b8437b87010df21bfc6028cf3068e0e4c2ea831909fa1bd25b1c7650ec20dec33983710cae09dc13c8b631242466c38986f4a6cb19c49b2537f8e1248725b1c66b0ce62d8a5e8cbd109462f729bec2db252e435a9bdc7910ec54de61b686f4a6ef465432f53758ec245543be5373871e2d528a7c7890f161b9c8a75371885e4c9e3519326a6df1c9c3c4536d8d521e329b5c6730ec12ece34a8bb2a6d31cac38553078e024c1a9b3c7270e171c2c1aa874ea6cb19cc59b50e78d2e439a9b1c27906e94d861399324a6bf0e343808764a6bb02cc34b82a2a39f473c0f8535b8df24ada86ec70b21b94d6607a846aa6af4d54603837f18754d561c6838717894d4e217859ca6a301bc0398206a69f1b5c36f914f0f0d4d369a6838d07122da29a6cc07071e2c729a5c713082e0f829a4c5150a261c4c1f0534789d6151a9a2c4eb0a294d0e1e98510a6830fe4016533f80da139a99ec2db06314cee3de8798a6731aac32f53378742225299ac2db0de94cce45585aca6631e443b0532f8cd61bfc3b040d581220352996c27704f2466a995c08b22114ca61f18546a64f0ff424a485b90b616b2992c39321ad4c8e39793218d421e3242ed0c90ef9216e42e885b263f1e4485887610c6e1de298ed1550ec54c6e1098226a6330f041ff5317a56e128c94888b2a583160496053158d421cbc305931384b618d2988c4eb0a214c3e0da8f6aa61b3fbc7f484751d614c2e89a830102694c260899132a60f0e343b1530583d63fe2981c3cf10460162980c67d0e1a1db297fc8a709314bf644e873d1066226297dc84d0e794be619c8316a5ef023c06652f38e0a4bca97ac70925e715cc3a752f18f22226a977c57d0b8d4bb626585cca5d700a420052e9840a43f2973c2670c5d4b9637d873ea5c7099c31952e18afe145296fc7f90f354b760bc8134a5b709cc1b852d9843e252a96bc08f01a94b5689a8134a5a71e6c3fc82c6a5a320741e752cf8afa173a966c3df0a214b2e00887b0a5931c2c18c52c78f8e1e3a962c57d07be13ac2b087130a2146b625f842f0cfe15f48d652c38cfe46b2960c6810ed94afe04780cea57b12fc2178494a5770b2c1648078a5731aa43c552b78ce21d82316c4a30c594ad61ca90fea56719f48a652b181e6034a957c68121814ab63538784a557155c85452a98d02160c3b6529f81fa081a94ec52d0af54a463ca85aaa4df1a9c2c6878ca4cb3ac40de8e9ca4330974117521784ca18ba909c0ef00f147762ab873ca3b7099431951c583763fe28b2c6a70f19451607880d2a1cf09ac43544978ca2125a863c3c108053f56859887292971c0c93248b985d2476a456c045253d210621688408f031d543c048a7808e4a72452c2e524dd227e3a991648a37489c28d40a9806e02a225dc0e90975227639291dc912f1d6c8e24895870e431a316c6910c59223e2e99290911b1ce487348858352252a441c7571fa92206020921890ab174c42a487f84c6484a438c2e1242d0a8634682a090d301248a2423784e208da1b4c75706d1177e2e885de824b00c409245f78ba617da111c033044508860198220879f00d41e743d1806a0f42052c02f0149028601780a0814700bc051413d808204f209dc0410275))) (q (ReplayFast.packedGroup 6 0x558e3cc87bd0255558600c805d0155557e186954aaabb021c068553f883654faaadc83b088955662e1876caaaf072419848178faa205aaaac13b247748ec2ad555381b24732a90c16f2a4155463d780b4aa9f1e9c0f9554d8fae1f1c09c554b8baa176ca9847fba1ea1feaaa4c15d0275551e0108134aa8b1b8c37785d70bb215342a5847d0801550e060849aaa831214a03553f8bae17642968402aa7b486c050553b9196233403c55399c0e37fc2d48d96aa6f114ca9ac41f07c1484637186f1242154be01c952ea5bf1b8c378833090330e7c40c88829a87363469081a7033a350ca888d6e858b4b7c16255338f461e3aa98c25f045535766f98e050a423572a97c10d011245eaa96c07500e618baa95c4270d8a54a607f84e48eeb1c343ba55278d4e16643c555258d121c6c8b551c9883a472229ec0410a7a3a723cfc79f0ab5548e3cd880d222d4a6e321864b056d14f602280431db23af430380431d7a011476c80491a6a34cc195832906464a6c29e927f2a454a6e0218ebd008a3b6494d87092a471c4c12d9522a537011476c8d35083a4a6aa91c41d0c6154860858134aa3f0e4c85b51c984b647222a2c82b10ad14f629e85450de95076899941caa3b083c11352a98e1e4aa2a8dc2e10e6e0cc2a8cc2e704ee0dc2a8bc1770269545613085eeaa2712c42548b7caa2305ec88c550f8e4e1e1aa86c0fd01fe0edaa85c0f701fe11aa9acc0fd26b1542607a846caa0f03bc97b55058d861af432f55038092011c0f355018c5201e28acd159113153fe12f822ea9fb13ac9ed54fb8e6a4df29b4c56526d153e628b84610a2953de96e8516a9eb19e49a7c397269d4e9e27593a6a9e71cb419854f18ce653be98e8778a9db1c3c3b654eb8e1e1dba44ec5d3113953a634d93aca9cf05c40ab54e58ec24bc6978873ca9c71ccc86d54e18e621e22a6fc5f70e7a0f8c2a98546a5fb1a2c2e992fca9bb1a9c3c54833906622a2a6dc8b129b3216435754d787fa1cd42a3522d8f3a48b2a6ac72d21b5534e2168476a9a3128435754cf8e1e4302a66c5830ee9532e0448374a23b175c88e50db8eba436aa64c765298f22a4a62d0b123c5434e38990d2a9870914197454f8b2a153aa60c2d9297f1ce419854bda9261cf2a5dc5830ee552e639f92ed909a222a2b5c679229907ee0fd856b0b991e1634d87848dab087c36a89830bc107fe0ff92eca96f098411754b58a22144c37284ef25ba1d3aa59c4ed2963108c1f054af87d24a9445f884508ed2236275888ca95b1d6c3999426a9570e6486a54a98d12199c25886aea94f09b41b254a58d024e1aa51c2bd0d61528639b86f4a9031a2438d9480a93f1c3c86a5481a90245aaa4ec2010b1e172aa4dc3d307914be645f88bd130621342f0873f04364be2a4cc6650ecd525e4328888a7f34fe445e549589d615eaa49c865113522463f88890a9230e1c3b3548f8cca1d9c514838f1619523639683492261522e3328760a9131c041c08762a90f45bc3bc54858cca1c043b0548387be14629bec75d26f952068b786aea8ff18a402d8078a8fb139430984048683045408b81478e8e1d0437a4057804e00840a393e480ab015402b83410f8604a2a3dc0db036e07c2a3cc117022a1bd2a3bc08701da4422413c00f000e11d405b83eb0f73209c3dc547582de04d438b9133225e1bd2a39c6a5056551c6082812888e3190c328846a88d311c43248468a8df1194228865ea8db049419e87c3901a1f0aa35c40b077e049ca2383cea8d300bc072878ea8cf180c2998402a8cb041c0cd8126a8c7015c0298051245f48bc2ad542d884619eca1654618e9a50fca2fc6770c6151762df86c68e2b1c542f7449d877e0f3a24bc4970939516e2d490a88f5b0f3c41187aca8b318cca2bc0730af5515607f84e6a8a701b42bd545181f21392a27c139001a08caa26c41d0809512e36b86e50a295126321865108d9511e41187c4a88b05fc2bd54438f4608caa20c07700de1392a1fc74d0c6545ce3329172a87b0b649fe543b8e661e228a9c73902aa454c8cb54398e221dd2a1bc44d08ba197a19ac251006601040af91cc865b0cd4373832ca86b099c214874d0c6950ce2bd87090e521bd227bc4f70a0a1bd2a18c48101a150be08c808906da065aa16c5e507c150ae08c86f4a8530414093542785b21bd2a12c30702690c4e1308027226a0c4c2f4822aa84717ac31a54218e261afc2f7541f864e0c8437a541d86521bd2a0dc7390a95506608381a1024d505e23e854107fd505604480aaa82702540c8541180fa02dc051940fa4361ec2a06c12527a204eaa05c2e50059502603e80b8a7d34fa43d95407810e03b4067477ba16243d43bd54058de21b8c1995403a2d650068648364a7ff03e405550ed89e24f942a3815121d945ce8b98760a76346549d853fd8e5a0cba9fdc1bb02ba4fb408487b30f9604ea8e8c03d23a112e620a85a901d212e26aac043008235529fcc84d0e7d4fde34a8ba0a7eb1c5c8cd8516a7e7212c2ef46d18da20d929f8c10902714fbe06e80db1f7d4fb604280b6a7d703a406f8ea6a07310542089038a7d31f2c09c4f07806200d40198f06a7cf1cdc30553e589e2152a9f1c6f30a95431e20b90c6a7c3213445e53df87c614929eec6730ecd4f6e3ae82e121c14f668aa8766a427484c15b53d781ea) (q (ReplayFast.packedGroup 6 0x12e294bc75d252d21063338840a7d307049f45237821248daac4c15d2b11581e06f9606a9434634a5056238e36588aafbc1092bed56b604295ac904f037c413405780ce015aa3dc16928f551d60859474a95f1a4ca57545988525162b44c1612d1159960b29664a41b0124906412582ca0492b04c0df2c1156be06f95ae99e7175467955eb84b657aaacbc1612b2d569e06f95a6ad4b0734aca4e2381e2388aa08c0d928211276207849cad470584a38546188525182a1fc267287d07ee2c581fa83ff163c0ff52e58e3a4b92990c72f26415a162429684acff1074b3f55cd82fe57329fac13127e9508e1309422ab6b108cada55c78b8a571aac1c1d92b0550f61a4943c913b1a4444e54678852519aa0bc419282d4f4e39b93d2a8130364a04555184ba08a29f7c0df27dd4fae07593eaa6cb19949b2488f8e42223a440c15b11012156390885490e31cb443847f581ba0b1caa887f4aafb03c4abe453d807e14f2aaec0ed2ab952ee34094baa633105c98c46d98c8e1b6289fc417227d44a601d9128ad431aac06582baacaf0b7cb2b569fa1ea0d92b4ec6370c76500ab4dc45b0d8d4c862cb9320a3b342bc12191d8ad331be439f520184c64802b4bc25d044d5a5621386c52d27099431a5691882a03ac3c7568f81f202baa10c42725c65084adf568d883211f4202568ba3fe18cab44c521021204f2b43c1d52d0e1aac97b568783aa4afab42c1db25615a0e02081610f39024e07880d12afa024ab40c57d0b4159fe3038400acfb03cc24281d9257d59ee324849aacf31aac24c567782da1e72b3ac035104a1e74b39c005079d59c607b92a2acdf03c497b4849909212dab36c023227a56e2b35c6530cba127ab34c6c528aa599e8698634accb0bcc095566381f2116ca0a547d88fa14b4a3e857aacc31f040945315a62a18aab2fc1b713f943e613290f8acbb025c04a865eacb703fc13286c505a5596607e84e6abff03e4aff565785ba00b2b2ac52d0b39594e242965181e6137ab27c69d085e593633d865ea697512c28a851326961532906c171241915162a283ceac971cc492153358eba4cd2b24c2a72c8f03c44535645885a1102b21d1710d69590636e86e50e9d4fa6ad5810927d1514e3d787c7016e001c09c42b980e2514a158c2b90ca60ac23bac67d0ee958963969624ac7f230c3bf563d8e0253bab1dc6a904e60adc1d68896ac730b6c1c990dcac6f1ce42a65635870a291ab19c2e12c4958c607792beac5f0d1c898562d8a424182b15c6df066158a607a92a2ac4f19ec13286c523a2119ab12c34f0661588e37c94eeac4344242345573820a55caa14c15b2851587e899958d0de958762a08156ac371b5c28b561985ca0472a15c11b2855584e03e9612ac2f18ac869c67f21a558560879156ac2703640515611841608cab07c03508224732b06c3bf08160f3aaa7d54f0145582e20d8078ac130214ad755f7805e03a40ae81b5008257dab03c1c52b5d58160e88206aa83076caa05603883212041ff5601891e074ca0355ff88ae02aaafed1cd0fba07caab3c0f92acd50ce20d817f0a5a16eca198402abf70bccac455f9885257b2afbd1cd2beb1f3409c55f385d60cf29fac0210036005401393f4abe30bac09455efa7d227f2af6c17f2b3d5286013824505ca5282af5c601048a1a7c31945458a8a156aaf4d21f03e9579e0d095dcabcb107420155e381ea02aaaf0c0f522110c6636b8327063133ce16c8cf2abbf039421f80a2abbb01fc051523782ba06d491b813aabb7099c03c557f901a1f3aab9c15b2afe55caaecc1c9276d575e03e80d9016d5756a3c8156aba7106c1ff55d183aa568aae7c261221d240e27c8509283d2406481890100f1573621285c50af5572e00a801b00f10c3e009801900f10bfe18782ff0de956de0eb95b68f871f0c095549580da01c4a4a55c9808206d48e755c7884a03f426f43c387860f82ae2c0070145570e09a87092269570602283bf260556fe1338630ab7b132c91c546582c65192addc30b222956e6045808d0cbd56de29895a2ab6b17ac1f055b3853e02d2a8ec2552a3956c63ed81f0ab5f11d405b55ad83820a6c05a55ab83824fb2ab8c0312ae156a60188167082a55c2ad3c07d087e0292ad2c57f293d568e0ba93b6ab4313ac2a8559f806e03d403c559d88160efc1f5959b879e207441852ad8df21d8a248c5932559122624484910cbd0a9e15382ad0cbd56660eb93b6ab2f148409d4125820e0bcc0924295849a0cf2145c28b0c760a52a11c423284548860f992210ab556562db8206863f17a418f559382ea14c40ab55918f36563e406833ca46b059c09392350ab5563629d811702ad562e245928cab13094419e5587804a0342ac2c48f07fd560e24792beab0313ac2b287090a2d55fe9e88126aafb024415380d0aaf707cc89d8126aaf3105c2479318a1f303fc87c4e238552091401180d0941b00d420991cc93fb021405a4885910a388c0cf8e2a93f328344fe839f13f155b6ab681ab033e3422432c86510e50cfe0b4833ea7f7036c9fd55778dde1b6c1e58516aaeb056cab9c105027108860068220aae347343e08126aadf03b404380ccaa9b55340f8556d9aca067468a556b8b060f82ab4c1d70325559e22d80aaaacb00d40198d9e9a7b34f40d4819f1a6d34f669e819b1ac9) (ReplayFast.packedGroup 6 0x15b41f056918ce25a42c03c65108dd4ea69d490c4b00b061c57858038df61cf2c00c68f199d2f2e2588bcaafff108428c57fd8092052c914546184ce5182bfdc13300f15fe6bfc8b1d06fe2872bfcc37d070628e2bfbd13f0a995fd62ab85aaafe70804b6f57f1859a49a2bf7c3e310a95f9626997e4afdb152c39a913ea6774cec09454d789d61584a6b57eb87fa1542bf4c69322d55f9e7918f05033e06ac77b94151c655f9633d91c0afc71cd41fa85468ad3069472641fb8b1607ec2e6856923fd5aa616696a8afc302cc76857df87125f7613582c12e0546ee8dd88beafb75a7498e57d9af7222fabebd6f90c155f4e32197d2afab07649c557d3a89211bc20f84e4afa3098c89557cf80da0b4abe6c2831d155f2e344869319015f260be8206af8f012402381dcaf8b2134b6557c38e624402be0c027031d5efe95b915525495ef61c5931caf77109c26f578f84de5e3a9a7c39721ae192c9a757b98eae09b48ddc42d23755ede38d91c2af6b1a248bb46418cde1902bd9d65d032d5ec62eb862aaf5f198c16093a32f5b493494555e38112578abd5c2bd06720ee2928c21f2746494417d57a989e215323fdc2d704da087c1b587fb05f55e9e1bf838316355e961d094a6a3830b348e04817830e437c40b81b0af475dbc7434f3f83363cfaa01c39f0d2a09bca01485d8742217486f57a1acba063a59ac6690cce2cd2bcfd1af2f3b197415b46d58e361d542e886d4af3719e43b95799a2520cb2bcbc36b10cf43d4433579585b20d1c197579384ea0aeabc8c7d703e95e3e34b842d10f55e360f483b8af171cccbc4c7870f121a9c2ce5787859a0ac2bc2c0cb03c95e0e90f813eaf031a54b11577f8ce6588a8fdd1fb11755c6e2e9971a8bf71a3c2fd524b870a09b4339924aaefb0e7c9e7577ba17e546412257798e660e4cb179325216e453c08981d728255dde12995229c47095c711577581de033abb9c0fb2ee3095c1694bcfaee22f3aa05c2e328155dc660084a517ad5dbeb4796fd0d8d5db639886f4aed70c0c37a57699bb25da218ec03b00720c72bb4d73b1ccd5d9e17196dcad8b05bcb625765815a5b64bb1c27922f15d8606582b0ae7b1304b9e974caebf0954122575d8d12199498e575b83ca078404780d0a3671a7c8d940a580fa036405257598dba1542babc75b0d5246cabaac70d0bdd5d4e7fb8f43034e3a2aba8c5970f115d3e1b7865eadb71304b6d574d8cf61304b834fdb9d9e3d9c0dd8fdaae971304ba4c42f08d545962cc9164ae275974b894e37835a38da3c6c7310d521e32430c85910c15d1e33e85ee8f1b165c3c64fd9807a00ec2f74f2981de229a739ce731fb2069c794574582a613cc08e57438e6e0cba9c6c5d32719200e40188b4ae831bac377964eae7f1b8c1709179031a489c0c5917aa52f1ce494b573da8ee1262b9dd5b901595ce65d5824319a95cde0c38a88ae6b19fc23557338e0e5b72b98c1b52a9d5a46216886aa887012c026860a8fcb08cc3f287cc841b0834a219690ae5f1a1c358572d841e0912b95c6870e3a17e2b94d22303e5553e03f80e1033a553ab93c71d0e7d39661708e589127174c449421985c60862b22c4a52c895c96450972390ee227205fc0bf02015c8638e85f6a38f078c0f080bf238d5c7e11885f8ae3b174c348886aae371a4443d43d580560f54b6e57198d165c32b8bc089032d5b56b6a90aeae2b224435a5713a856065ab88c07500e618d2b87c8210f9d5c3625286aea92f525c35748938e4a224ab85c82d0f413c3e2178f0eae13061c5434199804a0662b83c42f08d906660148198ae0b0dec85f5703813e19d414857019e3e39a40d38fcea37719d4435519d835a3f3a7c7c68b23753c3e25f849a9cb346741bc44639e1e3e3c0d08e58889f113c231865eadff56e405556fd81ee02bab7dc6430ca2119a8bfd0bf17553e4e34686b09e2f3b247e781bb1ec520d6012917e896f56e4953405980b220d425b4e5f9e2e3e4c0d08e5eadf301341fd802cadef096412256f581f24a8ab79c2b305621aac95f52ff8ca6195c32e92fea8e7090ca3953bb8e6e4eeab78c097011211b2b77c049008e0792b76c2b323c20aeab75c025019d5ba617396b306f15b9ea8a8632adcb096c12256e3848a0cb2b70c669052142e685c85eeadbf163c06581e2adbb17bca8a8226a35f1aac8d756db885e19ec938947708d95b6604480acadaf21ec44356d584ce107431a56d3a0160a2473c56d1930621642f082810d615b3e0b98156ad9b090c39b832f2d970ce439f56c984e6435ab63c0c1092d5b160858156843309c411e8218ad8719ac37f85e0a207135488156c18cf2490c36b90c0ad7f09ac94556bd8cda174410f826b071221ec3f490c4ad77475c9d651e98d4a090c8f4569f915218f4b4f56b9a15e5ade20e83fead6b43448aa9398ad67008c0138190a97352e435856b1813e0e2472754cb815a022ca6556afa7c25492b56c38b04d60b04868928b2d571fc445a531da63a45aa914c4d924515aa610083b6a94f0b5c1be94a6ad4f0ce41d9568b84ca5a2aae4c15d2b9151fe313947ea763175c9d850ed8b2a43b29dfc75d277d22e637988b8acd30994b34547d8b7251f29a5c4eb269515162098544aaf7058cabd5433aa7e50caae0c40b2b8151b60b2946ca5fb1c9497e44b982d6)))) (q (q (ReplayFast.packedGroup 6 0x1ce412096f92f51642e3e5813eb2133fdc85385a9214159ee321967ab1db0d3c8dc532189d663b28cfc2e126421e344e8815527762704390868f233e272c85f837b113e2452c83c039006e00ec7858e55034e3eea8cfd19f264324f448a987723724a2412c918d00ce01940359321320a62bc46d838912c964161c5838f2a754c8694491b9320e641400b8259048a4c844e85907a3724a2412c918d315d64168dc834f0d2a272c3399623138d640e0d39572af9b00dc01d90192f9a410a870d40b21c164063168843113963fe33895018df2536c95b50978c4e540276fd09f1dbe11d484b54e58df25392c7ed0a3213611d477158fb8952428a8eac69d009a011c21791d4a95f10b4a5752919d063ebc0d08f3a91474a4445158f98d264ca2c7bc8bb0f224cbac7ac66b304f478cc1388beb10f1a843979442b05346bcc439828b1e70e34c5f58f1985e5ed461a55cf8076573ac77c02907fd088e0b28345100e1ef43ef8129001a088a4cbc999132e00b2c76c70927b563ae15388a6b1d314847bc58e78b2a0782b05c04d2c156396217845707821262c71c1132fa94766170824323be4eec8ec832f31c305ccacc58dfa80222fac6ec3992b49636e1c9939f216e433c0869412b1b344fc2a458d7870a09b41cf98d58d2a22dac69c26305a55ef633997bcb1a319cc1c78762b19f0e2ca7758cd8b1250eac65c0cd25ee4d8ab8ac1b71da15a9e15e837b2d4d20f6333868d05825c54b814641907a1902c43c4190805461e15e82b08d231c943484f8f85823e3a400c5d10cd6461c931463990020daa224c26f310d110e22486390885631e2eb85d50c6150064c193a2916f22dcc6386cd280163263c88766b18f45ac36488b6b18b47dc12258c38d92470ac60c7330e2e0e641a39795062e43fc89458bf8cca1d8ac5ec7630d9a0daa320c5d10eae09b432058bb8d9a1d8a1e2c60b078a5adac5cc3d70e265b7432486770c6610741e458b784c208a2c5ac2e704ee0de2c59c2e10e2e0d1c1c98316b1633d940dd8ecab15f1c3ca7e58ad87ae14628a3c39529751a463489146b157096c19658a98ce24c1abedc08900595a7eb4e97db2d3e1d8ac53c1e1011e0792c52c717007600e418d58a38986550aa7dc71705b60c74a7d5881a2526204305587785b261dac50c7170f161934a56589fa3ee334ac17c42f305d6276a748cd8b13745c4c1151dd8e3e4772c4cc41d080162262e89888af1f1d5cbc754df842209ea38ec71d29bd625e1c98192ad37194c33d808b254e5a6ac4ac39306ed624e32e8466ac63072cb185803858245cab57c71b2d5e600ac48d3611751623e34e8494ab1f563c3e7588d8dee1b7cb66588b813e3a2ac44c66f21cd42d685a93a0aa4703aca9153e18e365edc9f0980294ef1c8c53b477fa2aa1dfac43c39d06d14f4e2c38c7aa64f0ff4bf5932727a6054c8ca46d18efe1df431e86d0b10b1a243bf588381fe13829a0c6a30482126c24a80c72681620620e82610c691b06360865eb0ff011402185fab0fb0fdc2a8587b868e0ee2a72c71d0cca5392c3cc6652e5620cc3b05877868e455ac3ac80b06794fe638d93f92f6d2e4e345868d172561ce2b790ccb0e35edc25884e2b0df06fc770586d8b1a50eac35c41b080561a611e82710565619e241865eb0cb0f2c28858638c861e1ac30c5872d89576e21395daa3df453432191eeb0bf12a433285ab11561d82c2ec5912875616e1a7872d0e9d61660a4834d06615e7e06591af21ee131420153298e361de2878c565271d21fe99484768a9f055439c85950d56032c87881e52f3e616411e823930b64f942a7854b012a0fc437982b710fe0cc2c2dc17f00f2106c2128496b0b316548a991972d420fdc13a940aaf3f032c35580fd01f65e7ac2bc3f1092d13ce2798196911b15844465855a89213fc238419589d60652c29c023004e065ac28c4950932032c2cf544f8f961f8ca27584f80fa02d2c26c17722314cee0b381072675612e21784c108cd612605696d904f20ddac23c02100da04d2c22c0f708d14ce6139933890975b0c425932e825744ec09558338cf660cac21c51309da0f82bd8c5d52f6146ce3ae91b2a33b069c8ce43d58cfe0f52b74c2772dd1581e0429606ab5b0374ad64827881a209a02bc05f00ad51ee0cf947aa9af161ca6b57e98e465fa22fdc7210bf55d2e33d974aae7f195cb9f53a38cde4e8aa1fc429287d4e3e396938eb08319e49c3583fa21e01e40238496a5f31bec97c583d884e18d403784e6a92701bc31a52538cde4e8c10f9252a5cb19bc9d1949325c960eebad80f103c960e61bf8383164149b69368ff4b06f109426f5835999a183466a583389a61b1ac18c67b2c4e1b1ac17c4c1092960b61be8b6cb04b01d4c1254ab8d0250e2388c711295560ae33e8fd8907320e42d547978f2e4312c14c0cb21ed50e61cc9438b04f2164c1152edb0064bb4c11582580da1382c11c68b09521abac10c67d270d5d463989750b03f12842e647858b121e12a06c1052819607613783649f1f199c7c757eb8e6a5faac0dc84b0ec160661e083e0b02f1efca1458158d3a1262c09c4250572137ac08c4a90d69603e25886670d69603634486aeb017199c59d54d38946534a52cc6710cd629629bbc69d26ed55560b09554aff71c5c288851507b25feac04c5150a32) (q (ReplayFast.packedGroup 6 0x4a4c6b9854702a21e1cb404d739ae607442ce598d9bde00f437186ef0de21ba436d806300e201d494c8d73331716dcb0257fb84a21e7a876c03d0dde17542ec807500e6017c036817f2ff60f8202bc6570caa026401e86e30dde1bc437485d50c8a175c2ed85d90db6013420b90c725260f8423684bf098611f402b820702a243b4283929880af05fc02b59899bde660607a99811c1d661e34794eeb30b1e1c2cd57fbaff61bbc36d83d90a2a05dcae58134b3031184057597b8e9e19342ea86450bae18ac6cf86c6b28b17542ec841f328908ae1158e129bf737ec23a8df28bbf1bfc33585deabb305c4aec57db8092044cbed422bb2f637bc37786db045654dc28a8d8d231b16e40e68db781fa2c260bf8206845765ec0588def0c9a1bbc32b85d50bae176c2ec86db1b2e0734cc0913f082e431ca9f83e10b0e53e40c99351330a0eac1d68393231a08ac15b993b327236dc58459858cae1bc41b85981839a02c4326865509326604cc1d3ad0b41660637786db0b6e16ec28a597f81ea081a91ec0fb0dc61b6c1328d9f247a017c10383af30e5654637785d50bb21b6c2119950b2f737bc286997b1b1a05dc88c81cd32fb636c0c9597b8a1a382acbcc177039a4a7acbbc1c9040d65d69739872b2e70eacca35971853a1fd2cb7c17b32db10942bd517b821645eaca9c64532a565ae884846ab037042cc0d59698dc61bbc2d0859b32cf076c2a6596585d65482cb1c45b2d1d654e36d876cb253011cca94c51968e027c628591f81de081aaabc3472a41463637186f1231a555c9a8518d8c9a195c8c6991f0dc61bc4c94817106615f6e2ed85d9006e5f6acb0c25705524632cafc7db101257ee0b295fab2bb17542ed98b6b2b7075497b5959849a08caaacc64d0cae0adcc9b537db26e556432291c104b64df2aacc2cd0dc6193432b86f10c8a1b6c1a791c106620adc1dc927301e651fcaac9928b2af011c02582baa2e31ac48b898beb24b1b8c2ea85d70db66492902d9570096193432b920532af1bc4cab59538072176c2ec808f021a00b267bc6650cd633dab9bd73715ed60b63eb81f0988360b41c6837f188160b6555838114a148c69188c41305a30326f5d565144536de6db99531bd546aea9091aaaa6f17542ec9536b2af4f1ccaac18b031a45eaca9c2991b89653e13386e30baa175c36d92e7247a3742ca5c38716615596ab28c41071e2942ab2c38507062aaa25cc6db324612e43b7956504ce0d3c9be9952aacb648c25c86db0c8a1db4371864d0de24b7cca186c72aca4df49c7927328ba0ee419780fd325264daab2c6e30de2096c1974867a746219ca53514981ee377e18791089bb310a46cf4dada29234de0d3819d1a6d3686133937c9b3f0994c634d9d9b42343421f8d9e99f719542ea86450bb255ac23683e08973652c13399230d5a1b8c32686570de2175432285d7069e0d1c318937d329e552c038841d08525594ca990cf19f648c46ce8dd71bb2375402291c10d8e64dc1d78dad066e360c12484b908e611d46968ddf03b6034aca9c64d0c8a0ea43634cfbb2960d1c606954b0cae17548678cfaa46348c41c583851791653e2ea85d704ce653aca8d4f907c1374632686450d8d345668a8dd1087e375aca7c4230c6165369d1882d115e43428a4d1491a7151fe908947eb297648cca1994a99f733ec620594bb2964844c91947f8dc61bc4198832f02e219342ea86450bae1b1c21380fd04b651fc318594b8bae648c37186f10bb6652c19751b9859a46e2ca5c3b9059e0b341225949859a0ee2ca3c6e30db61d3aca2c45707c1650e37186f1059e0b348c6832eb28315f41f04cfb99f62db41be8d9cb25364a41034cfb99f6087c5b6546d85e651b2c9fc7250bf1606e0ed95928bbf606c2ef593d8d0e1a2c645593b9b4e37141418d28b273369c6e682f31a9164de12d918cb26b17542eb993380e201bc3175931abca1262c4cc5d70bb26262c97c6ff22e564b637186f105520cbac95c5d50bb65542c94c64d0cae4b7c0e782b6b24f108428a59258e9e10a490b59238bae1754315834f0dc61bc4c8b832eb243095c1dc52138c9a195c909918cb23f03bc15b59178dc617542eb86db0c56096cc81c74f31db10a431757af871a588abd4c42509c95d162ea9920adf309acbd7537d884e631a970c4eb0ac21c3c97052e58e2e0c749be528981c2058c0d381f0a3731a7c8af4259a3464a2412c824105c20554c76919f2e7e1ce4913875d09e24f6c8dc83790cba4b94ba28509324247242a652e5848213c439c97a92df200b427b83c8a373467cb9f928904b2090439c82e1244e13c49ed987702aa46e40d9818b222a5ea4b7c802d0aa20734282850107924604b6c92e4a9fb3cbc789829d1d214b967a18f771fee640c7454259a51246e412c977b072a647ca7e99172372467cb9f833930ee5d44c908bfb16b633549728cccb24313ac38993dab23f53f4c8b98ed2ea2337aa7ed19f2e7e1bdca7e591d8e421a3cc8dc66529dd645ec8b9289237263b48cf973f04621ce40aa84eb27b6646c38985632b7d138e2718778b23715341f185fab23313ac2a654c5a98a2262901c4252405645e669928923720964bbd837b31da0ce43b288af109a645666899138e361cfac88d01b208a0a0c746590f8d12643633296228bf7478c8be85faaf53) (ReplayFast.packedGroup 6 0x17646998047010e00b410380b98dde1bc40e781cb0239015e0e980ef0dc6175c89f80d3220265a2029cdef0456015c05c85d71bde11cc89f86e30c9a195437785d50c8a17640298dfb056a141c0bb850d08460f8423680f50dd258142a699848dd3108c15a850d02ee175c2ea86e90c561b8c2ea85d732e91ba632286550baa17641f0846d01ea1b8c32686f1244e60c215ac5d708e644fc6fd86ef0db60ad428a85b70dd235ac2d046e98de2175c239913f1bf6073437786e303a202c401e86e90db61e9491392988f4b654415ac5d708e644fc6fd85bb09fe195432285d50bb210841f0846d056a03d40bf803d0f7e1b8c378922680a737bc02986ef2a6e1b6c28a87a5083e03f446887f89323056ca0648d180961b8c37883368ff31bbc36d851502fe00f43dfc7bf00f11fd603e87f48f7f0d2c96f47a5883e03f423985c509ca05fcca2953732ee0124058803d25261e940a88db08f4b01240bf90970af50ad60e88d4c80a737bcca285d708e644fc058803d02ee014c024810b13224a4a029cdef0a0e17542ec841f07c210ecca280fd0bae11cc89f86e30dde153402987a92c260ad469140539bde141c2eb8473227e107cca2803d0f4a37cc69180531c091e9628385d7227e1bbc371854d083e03f415ac5bd09ca490c2cd42338b7a65e2029c0d9005e48940bb80fd007e02c43268657081e014cb418d9b1ab2557c88d8d511aa6368c13382b51aae01e4141829b1209014e0298247081e17542eb86310e7615742908d5e8173175c239913f0baa17646c384751b12364420f9537328a0f84685843b2c261ea43df80b90a0e362c3f18d0b01b200bc01f80b11b4655646bf8d7d0536092c1198d9b04163604aaf8d7a81731b8c32686ef0db634e428a94290b72353c298998480af08ac6f780b900ae361c3d285d50bb2105c1f085d7218e44fc058864d0caa126c2a08d4f0ff211846c647f9887619543228d0b08da584c28687a9302e34e23d2cd870bae44fc23e8d9080af37bc2ea85d90f4a107ca9b80fd328a0f8421d80571a3650440d987f880af17542ec841f07c2175c89f84c1097e431cca280fd2a6e02c46d88057039255142b2862a8f4b02c46f7803d0c9a19542ea85d708461e94026913f218e126c2c3859526a218c4ca7927e8f4b02c432686550baa126453486550c9a02c424c85d51bde108c01e86e30bae23443d28631329e482c6f7842311a2567c67d8d5c8f4b02c4326865704ca096c6de8db3056a0a6c51340b9845637bc6ad80b90f492646aec80fd0dc61bbc28385470b7a65da3dbc7e70f6d02e61f184230172036406e8991328a368c68840b98baa176421183e108760f8c05c87a90f66584c4c8953701fa65146d18dab1a22343405d81b31b61343614b829b326e343a4c8c5d50bb2108c1f080b10c9a19544c840b98baa176421183e108760f8c058864d0caa02e40d994111a1a264624c8d1d08c243b4468959f04ca096c4c88dbf053636d2686d9451a5102e62ec85d508460f841f180b11a76369405c807d132254dc07e87f99b5636c205cc0b107c6369469d85d50bb2108c1f0843b007e02e43db87b10ff2486c0518991328a344468686ad058e4df41258d0e9a1b1efc2ea84230bae18bc973824704c2344c68680332cca366c68385071a3d36c687682069b571b8c2ea85d70db6134c2e2862b25ce1d3a4c8c5d50bb2108c1f0864d0caa195c24c8d1d08c223448768a271322567a6d2c423007a48f269dc423007a0a5cc9b8d3b1b6a0a6c91e8dbe9a77108c69d8da38baa175c6d14d3b9a760a5cc9b8dab053a36c269dc7bf05360a7c69d86c51b75366e20796769a77175421186e30bae1b6c317862b25ce485c1308db91b36599469d85070e9d1e962ea85d70bb2362420f994507c2342c21d807d01b2028c3d287af01720a5cc9b8d7d053635fc6d1c6c5242d356e1f1822b0162193432a84a10932356c6f78d8d0baa176453484232ad635762ef8a6e9ab737bccc08def045619541f1864d0162128424c86e31ab6368c27f8d5d039a16dc3c385a09abb1b8c37785472bb235745314da38baa195432285d908da52c26adc65507c6193405884a1093237bc468803d0c8a4a4c6ad8da308da35b26d1cdef07c6195432680b109421264468803d2526356c37186ef0db61bc43749299142a040c06f803f09fe369468f8e0502e217542ed81d1331616dc9a880fb045237041418da29b4b05c450a85d50bb636940e8998b0b6e4d4407d82293275369650a85d514d2176c6a295a9048e08741148da49ab70f8c37186ef0a0e042c2a68a630a1a380c2908d5a9ae70e143b14d6d8dde17542ec86db324e0f826a6c5310b39264612d82b4845737bc11589911a9a36342ea85d908c20f8403880ae9a9b342c6d6850d1b1926461158def3312383c2868def0162383c6a689911ada1954a9b864d09321b8c6b985b7330935ce6a281a11a4535b632a95370c9a353424c84ff0dc61bbc2ea85d90a8e15340e885b7234e0f84b408d6b8dc635a632687869a9b54dc01e864d0caa1bbc37885d7009a44fc8639293093614342a0811c932337bc70795371ad613fc6b680b1007a1b8c32686550dde1bc437485d50bb21b6c24c8d6908ea1434cc683e11ae6153494c89911a9935ce2be86551bde54dc326849909fe00f437186ef0092))) (q (ReplayFast.packedGroup 6 0xec3be827f122a1b5438b871311de37444f3821f12de25e41be89a90736393a4d4c09f11b525be48a86d511de3744389827f13ce087c36b877d006e00ec034806b11b6027c72991d90c6123be36a871712b223bc48a86d50e2e09fc1cd877d0e2600dc01d89bd11d2234a488d0d10ec60e144a848ef8daa1c4c38b86f70dbe1df448a867525b60dec3b188b1130625649d189bc8dab09fc4e58915138e1be436a90d1279625641c2936112dd1b5648a88d7138e1c6c01c803d116222bc4548983109a42c439e873f0aa60ce428b86f3314a25649d189bd2f6e23cc4e1427f938e09fc46b8039007a36942b5857f0a26154c36a892127c2247236ac27f11ae271c3be8675007a00e42bf870f0a3213a46d298dd237e26f44ac896f0df60b5c36a477d84fe1df44c0484ba16245da3bec03b00d201ac869857d236e18d213fc84b130226e446b89c70e3609fc4d489111372235c4e3871b04fe26744e189a923c61df446b89c113b2090c4b783a113ae23ba4d4c6fb117a63dc42691dd122a26a42758dfc9c0b42ec701d0d931f137f645f88bd1306213437d8039007a4e8c39e85530a2e374638b870f12c92776166916093b309cc8ef82e110c6090c39b96a10a35275e0659786933b19b4344899c92330ff4318427f9096235c3aa8065006e00ec01e806b123233044f289890e2617bc479866119ae139c13f89229233235c6e889d71b4a23cc4ee89d90df237f448c4dd191ae212c032803b007a01ac4de8da50e2617bc479866109ce37444c5890d130a1be46fed36b1bf7263c4544dd18eaa00dc01d803d1ba237ec4f6827f8d1212c47419015210e37f4357843d04fe5b5a6fdc71b007200f437c935b115e213439e91dd0aa6145c27589a89ba32494490935b0d1212c4a6d4dbb8d12199c4cec4b113271abc443898fa1625eda47dc69329dd212e46b88fb138e212c4dc49558716588a425c03b21a64aa401b803d2e9626746dd86f90e36255439e8553109626f24aac6f92662226a488d8f91325212e01d90d31b761be401c803d0ec2212c45788a9109a42c48ee98f9131e2444275821f0a2e1c5c4aa499d8e3600e401e89dd13ce24944ce86fb31f222fc45e8983109a4e8c39e91dd12ca154c4da871724f123ee01d806900d6599a479c03b007a1c4c33b85ee91af235c4e848e9843e5ac246bc8d711d244146e888f322ca23ba479c067007200f403586d71bf523a66e89105138e264c4dc8e03139638ac474803d0df21b9401d8e0b0bde198433b87613136270a474ce2b1c06272c88288d700ce00e401e806b0a2e154c2bd878d0e6223ec47488f30df2617c7024e2b9c06272c36b87131372382e4de8993265e22c442c866b3046490c4e14e05a48623da46bc015002606cc0c8910511ae5f0c01c80670b4e01ac2bd80650366081c01b88d303d6271c4d485571dfe391c0d08f8092e71484ace48d791ae4f340d980150026064246bce050366374446b806700ca081c3af8015002625cc0c78187070e382c1cd8e2b0dca4402715c7170366374488280670072005401e806b0a2e15ec398936d2b2658ba705c039006e4972702ce051ba2380c4ee4dd1807200f488092b90dae1b946e885b30a2d38162d389cb1c0744140338039007a01ac38791011bf71b94398857b0a2d37ce0e08f549bdf1bcc28c4dd1807200f46e5c6d70dca14626e0cf7d1d523d3a6dfce2b1df606747774dbd82d23c524bac9751b4a25e26ddc66b0ce624726dcd29b238121ee2e8887b0fd24a2a6dac2431b671d341964db1a7460df4bd64dab8cca464a6d2c70d3055368e16c834731490c7638b82d90639362602580470cba194415d4d878e7256826bfc0f12ee135f612d841d0c0e18ba6bdc417303135b61418f589ad7062c17493c69abf03cc20c84812b0e1002244c2a90912388c30480929abb00bc01f95529ab707144fe4d5980de01ccaa391089aaf037cb074d5384ae0cb26a8c1b502ba55326a7d21f03e1353627c85090de9347668e80529a8317542eb99250c5534761e586db1a3934fe37186ef0a9a1064aa24d3b82ee081a69cd57700a5347e0bb95949a3b1bbc28c47e5884e368a2efc3bf07d5013e027813889771f9409c40539bde014c27f8e0e83ef039c0fb40b9820e06dcabd405380a637bc2ea85d91c1e54dc21183e10a1a10ec2308d3904ca02e468e84bb1a82069c68f40b99bde383ca9b84230baa014c0f495390bb255ac05c85de9a7337bc2118e0f2a6e17542eb8d391ba24b9a2efca8b0bbe2a4269ccdef1c1e54dc2118d389a3b34740d38d3e9a731b8c36d997a9a63438caba4d298f32486c68dc19d2bb9344e0cd81072ae13446ca398c69a1f099c8e84d0d809245ea67dc70324a112ee2ea85d7318e18bc39d86ad097529a60db9608944f06d411548d18a421e7a3fcc045008636ca3dfc1691b951e960db97292cbd1ba608481c32aa908ae084955480af1434236405380a6015c6cb408784ce44aa02bcdef0456021c371864d0dde34cc0778e1303a6015c103848f02e2153415ac7870b3d08ae70785b71c2502e62ea85d908466502043c50709fe35b405c80870b8a34c46d881d31c1502e632a864501fa5422043c4ff0a0e35b401e864d0caa19142eb85db0bb211b411585bb0ac2431c24a8d33008e021ca0380b9005908ae07a817f0bb6) (q (ReplayFast.packedGroup 6 0x9fc03482d31b4a00e401b803b13c624744ae82c11ffe3c4c72e88db05e640cc81883ab11b2069c7e148db807200dc14482f51c510a1e034806700d6016c6d2873b0c69016e02d828700ce09fc032803b00d20b4c7ff48d7910647c446198848fdb0d3c3f6405b80b6019c4f688f310950a1e02d806713da212c4798286887b06847c8428780b60a1c02d892511ca016c03389ed10961a543aa827f00ca00dc01e806904d619a410f82d313ce40ec72e8dc30e0e236c46b8889131610f485948e580b6019c4f6884b0d2a00e44f7871b12263c4c4728da312ca1bf417994b89227019c13f806500d20b4a479c2c11249239602d806713da19a449248db9fb2233e33086b0863b1c5c87242879b462592033c05b11ca0a1c6d18965063a0a1c02d88db00ce019401c803700763c2c72a990703423e3480c96a520350c7610f88f2850f0c74472884b00b600dcc20842b050e0a0c73683951226087c46789749227212c01b8951119f0e7c73c428791ca0c742159841109609ac01b803b1caa401c1438395002a25441cf900a802b00ec80383951b4a212c34a801311b2233c1cf877b1295004e1ca80370076395401c8f0b002a004c0d081971f1910ae01b803b25410c76472842b063a0df41c488cf11ca10ac18e838906f6212c13f8065006e004c01d89130fda42dcb6983a3123e0bd47ff8e55075e3eec0b191370fae1f1caba8f5b06463fec14f8eb503aa033248fc039006e00ec78582891c65244e01c803b05de0bc478547ed807200ec80282f51e350c76215837b063a2562215c05b08561fb4479c8f313cd21ee16b94028fdb016c2158da312ca212c472826b25161fb441693a2885753ac4258da31b4a016c1ca842b12ba25d416b94030e361c844f2861313c110ae3aa884b0d2a23941358da3072a00dc01d803d0cde10ac48f88cb043e21ec72a843d2019232e425826b0d2a232c4a889132e0510ae13f8017002623943aa884b0d2a09ac6d18679072a09ec3ac89590cde00dc01d803d043e21ec7ff8da708565414235491f909609ac34a895312d64a2c489c39f0ef61fa2472c05b11ca53ac49248f78cf21c1486048e580b62494c20837b1096241c1ca890905ae500c38d87211246184c48f48d3873e24aa400c4b12139016e02d827f007200f440088d3115242c447b892f2f6a25fcac089890e3654949d0839f11ca467c4b548f791ee234c45490b100b624dc8e148f791a622a4858805b2f6a25144a397b711ee49144ab96ad1225251e02d803b00d21ab403590d3007a00e4ac08634928b00ec86989bc927b630ca4549318df237eca4549158962428247bc05b0d1245dc4d948019002234e02d866511a624541c78766900320046d18958909709fc49e48019162496c02d827f127a234cbef891480b720044a389610e0209fc4a2869500b64adc45490b121ea26bc4bb893104fe251401c803d2b02096466b884b11ed251e400924519ae1be438d827f128a1a5402d9163256d2006479827f127a200448a484b8e364e82400cda3128e016c3388039007a2004425838b12c61c6c39189e52b0226b24b1c69529dd2006033806500d201acc82826b0d2a016c3aa806700ca01a40359263100222c44c18963013e10f42f1953a92c7498c458925b00b609ac3388293043e25624a3c6ff0e02212a49bc27f007200f438d8723128e560449b405b80b62452495c26f31a9016e6d1805a916f0e1445b405b80b625bc13f892b128a26a466b8695249622a438d897721624e8447b919f126345dc4d8492b92560e2c339827f12622624bc0892e9263434445490b1006e00f4ba589c731f20e2c339827f2f0224c2495c67304fe019c032806900d624ac4b18695320a588a4b7c6f90e02258a02dc05b0dfe1c044b7884b91e6257202dc27f007200f402d89451352560434a88a9109626c202dc75f04fe005c034805b0cf624bc925861312d6091443849af873e4e6a4d4c27f128a00ec92590d112ee62cc4b04985a38626068aa948a92df278c4c2870711ad257e87a90b107421b42488c155065923be45f88593019235e01d803d0cfe17ba3bec6890d6109fe13f88d7007200f44b795810efa26d4391891111de249445f898304fe49149d1896491df1df446b803d04fe00e4ac089b50e46244445f885910ee1c2401d89e711de17bc30786890c86192c33089e90d6226a4447491184fe235c8f1877913d21a2430989ec8efb26bc488877d0cca00f413f80392b0224444af924513021d9a4d7c91104fe00f401c9581248a257c931898186f642fc907890892f3090c3a693fc92bf235c45490b123c6247c4af97b51225257e13f86131241244613f803d0072560446b89811222478c4d7872312f21de2488c03d04fe00e4ac089810ce61c2492288d7007622fc45d887710b21e44868895712be1c8c347891112ba18742f789610c86192c2fc86b1135308c48f349118ce609fc92286ff24c65c1448849818ce609fc92288d70c26183c4c088bf11761e44868896112ba1a2437f96d124c526064c0994d12c25ed44ab498193c65ed44d6496f92de4aa44c0827f248a256401b803b122a087c469809f1ca925e613f88d70d121a3c4e18613138125be6d2806700ca01a403589be901f15fc40748ef93ce18744f6477d84fe247430e89208dab1a24c8d427f806e) (ReplayFast.packedGroup 6 0x127a1fdc155215e090c35293bb07f648f406297928887027c41d925b2752110a2d5c5ab10c21aba9b6c1fd03f201e2223c67524b620ec04f84469f270b047c95341826a009c113533da2f60f2299cd4d523fe433a99ac66527b25ed2996c7090ade4c9e393874ea5ff03e427052f98112063a976c41f09c14ba61749192a5cf22748be92a4a5cb03dc1694ed787d23b5a8d8c72d069e1d3c36f820110ea616403585cc86b70d741ad91b12206173a95dc74d077511261c38448a53315bc9bf5297869e0eca949c033008654cc4a952658386057c843957f222d062608481c30311484e08681d9031d013e0e081090f5e1f1c02789fc8027004c9094d0d80263432901c013240548160099204a4c3004ccaa50978026425a92ec0132c15438600990e0a4a7004c993525180264d02925c013307d491e0099376a48b004cbfe524180265f5a0fdc01303f548f6009940aa473004c94b522980265cfa8e3c013238d440e0099102a44b004c914520d8026483290fc0132cad48060099200a42b004cb45520f802656f28ffc013265947ce00993b0a3cf004c9f251c580264efa278c01309e146de00992baa363004c974519f802648e28cdc0132429465600991fe9173004c45c5193802646528c0c013230145ee009919aa21f004c887402d802600b203cc01300f143f600990fc964b1d740c948d182c2234250acb2516860e1c50a51659cda0a0c8034439812e10e288dc75b2ed943e614b81b3256227b22a7c0130a9d43b60a581e48eff1dfcc5f50e58d521a8412250d9a722631285dc013084a47ca859d265038e06fc7ab508782be04e2005d5d909d6002a814c58f2f3d2636339898c92bb05fc4ae4489b2c212226a8c1091aa100de13680369b3701146cd500d85b64b9267dc66f19f5368e34e8da29a53196c69440b9833602e2483c4a5120d40163ae93389aaf00fc6ab4d11884e34426d8c26d1b613f661d499429f7705c4cbb4d738ce635ca7a7c1712c093c560b8998a878b19441e24f0b8e0263ca77dc42f31453bbe37c98788ff70df43fd45df8816177a064c437019135fe1548d7e9d830924b084eb981b6597a754c7332c5d393e16c98c097271a245c94e4381b2613a715c717267938a638b9334862f1c5c18b49b389d626ca705c0411ef137f60e595069bf70b2411c82b09ba31c5c97c4dc38cc65b426d2c6512fa5205e1c188169b4710bcb9e4d298c964bfa68dc7532d2127be381925293db0e8cbf047fb8e061fea42ec72310b927a6213947c93cf109cb3449e5806a57024f1c6672c892786009842904ca485200bc3112a39002e0e49474800710fcb3a87a90146000c005801693af5634a0e431f8e2e0c7a4e8c43f1225272e7fc9083037e3b8a4e3c38f071628fa4e1c79110220b5ca44863b06c9045e19b832f022e5b3a224c187089127068978d4c937f23c44dd88d500be0174023804903d6081c92b9260937b3ddc0e08ee0923b13ac2b2891c9373190c3248498936b1b5c36e854c9367013402485650e5615324d8c1bf037a3a6a4d6cee3238a3de24d4c42307be18c24c6c26d070a62f24c5c4930916197a4c4c2990496513a18dc717063525fe077960492ef05ccac6941e92eb4514249964692df004ca05919692d7004c8a091b092c30b644b0496588f6034c06784e509be024434f964c92c7004caed49618e724e9a4aed1a70af525660178d288173036c05c47a581b61e924abc165034e657c89b43eb8f6a20a405b800b07d5254e12782992c210f461df840b07a11e66208803501d205a43cc4951805e03643c74947abfe559c2894945af16167a49bc1392e1e0e92497c48f280d24ae275872b1319249639c85470a9a05542d0484380e201bc31944778e3e1a2c1f485f7108611da491c32d270a0cc2490c0cb0d56491a48fc71b0e42334248ec7090a29244e0708d1a921b198c38f855725d9242634588592e19241e216868b08ed23ce075879e91cb55fc09f48db853a0a6c81448d99d823ae414c8ece851b19a413582c10519235e79181a71cd9232e0128029032d231e07994309107104c1e7403d833a00f2425c1610275032613a80c90131203e25884a518391fb634f879784e60aca13fc01304ca01e2035c01321f101a60098049248100f601780e12b91005e01a843f08224c0a009cda304fe01ac009806923ee1e5c3198013002e00f439398632e651e5e13f806b00d218ba3a8c65d08d510ae16096be85f31a9ca8742ef89520fa484942878e661d4213fd4e90025019eb5590c480cb40cc72e82891ffd016e38182f88027004c4e8403b8e2e52b201cc6790d8d00de1c1821f0f2e529a00ac39f1105004e1438da300b6019c425827f119600544908923002600dc1ca8909073e235a01bc70500ca00dc01e806b218239b482f8681121a10fc832880f09cd004e0098287002a248c42580671b4609fc46582ef0fd9004e00a8039006e00ec7858e550026401c0d688c68027016c00a8013118d005642580671b4609fc465805b11b209ac337821f08560052465c9610582241a13fc06700b6368c032827f00d20b4c01b803b11b6241c7ff8e5d051240cc1ca88cb12a6160cbe648db80ca019c13f806905a60a1c01c803b11b6248c7ff8f1305e60d3c81848db9096019c02d8da311b2019413f806905a600ec72148d980ca))))) (q (q (q (ReplayFast.packedGroup 6 0x141ca588025015a007c6bd966908460cb46da825b23a2584491589b90b36597c85e901713f628fc51989ed1449394638287270e9e13fc728876cad6342f40ee80c10b355a960fc8182ad2303c403c568b81c6039c06e8e4503a6387217cc59f05f21672b44d8a7032d41561e5805321e21d6482a9217271d5a0e57596779852061c53e52178aea0d040ab50558796014c21192a90c521c143ac905503a2456c6bd938f0e5a21d427f84f7242e1db419486430c15456e8ad9300844709441798222acd317aca5b5055896a0e64a9083cb00a64aa41ca938f0e5a0d3c27f8c49201a52c401288cb015a597c51a9017a02e41541798f40accb38c473082f31ca5597e7448fb303423d02b2bc4dd020106562b284eb0e565484ae181950a9a1654c4c565185ae0a4ab08c0ef01e20ee2915d65b2455516e21786a309314ece024929780960cb285ed50303ce07840778078a01b12d41cc94b69fa3012c12d80789e073d140cd8ff89ca3190ca874d33842608b267dc0f1076d32de0d681ab1e0531d60e583b698c7132c262807898a7311463a8bd511d22cfa60bd45b21452e2e5d684a5171530562cd81d31371303e25884a314d92dd60d28e8c966f12946394b0b951e295c2528a6685870b5c16147f19cd63c840d38fd0896b4a5c38290c10c8643fc31482650fe218bc394944309691fc694b86290fe225b6038807705a5252e395819490df203c9d98c36901f203c60984a9181d207e325864332ad1fc687f8629271e1cb41a792f3196e01246da466f806a00cc0178e50817702ec161c2eb166618a4396834f16fa0b0c337866918c50b0e62c8c57052709b41be873b043e36c44a593a319f627bc16190f510de05941b587f106860a4c40387bd283102ee1758b330c5202ec40f837b072a305c396834f2df2314a40fd00d12da1cb425a40bb817640345ba40bb83660bac4878b33074a207c3da80bb161512d61a78cb6817706cc3148395182e25b460986690d124e3c396834f0aa610a48e285ab181e12d4a1880cb017637ec6998c490c5d2c2e1758b330e0a430487f86430c96261c8068c15043e401c1c48a40930f547411782c90565243e31489871176204485e94a7166e243c45f89830e5a0d3cb088b530cc61c0c2f08cb7271e10a41a78629294e0b5c175837b303a2c2c6da95211e5e0bcc8255611869e1cb41758b7ca17b42f48068b22a5b307a42d650bd930e22fc4c182eb0e5a0d3c80693a318a730545bec5d51891261e5be898705f2317a624d3010cfa1c143ac874f09ea13fc0a39733042617ba5becb3316fa529c87a8629310a4644667860f18c6311e33792d896fb18a48069885182d261e62a862916661c144c3837d294e205487a925b18a6312433490bd189a44145be92d9051a311c10d867d260217bc8adc4ff271d42f63148c492f6a4e046214c53966618a44c38c53310a3162629c62918b2317c254868b220a2dfc33494a7102a21648ad4987ac22261c8bf8c10930f18a4bf48693310a45ac4c38c1718a61c6485e56118c523124607988522fd450e1289142ab9716fcc1b514182ea248a801c30f2b96065a784d4e90b4139de80181651e11255e8048fdd1ed23e9c8248e77036a255a314c6790c261c143ac938f0e5a0d3c31484292ca2248c02492732c22425c8ca83b901fa00e432691410aca055ab28c429069e470492a80fd241a05fc196804b212d593687e83b8a49b087c9d1924d21894b3e26992ceac8b0dfc43d4db5865a36d412d862eac231cb41a792f30c2618a4b05925510ea248c168814904fd582e0fc81fd212d5816aae81dcabff50f4894938c85bb0b7411455dd8b161722aedc2050406425aae4c6c5077122ae137839f06d116be2d788ab0ecd570637a85110796014a9c6c2d906920c6a28fc71f22a221349c685f70a3e1cf2adec389166150e6a1c8643310145fe9a791f522fe2feaad8c1a91c9956a6174818b06e5565637d882d109a178439f821b06720c5a8bfd2b522fd32de65b83b2a2ff47d41ca9595199a2a241c4917f29d6336aacad1f516b545feb7c917eab0f09ac41e557f8d0239b4b479064aaef1a94139824323be2764b76808f057555ae393924323ee640a99fc075267d559e719843f1e75557e1308267063555664dc86c6aaa760a432e9193047a5a82aa6c9812f69551e347889eaa8b08c44475543a70a21d2a18c243286154eebff8514aa6f11f42cd4bb38d1e1a245d955338e721cdc863552581c206746a8546d820e51b24c4c9892b61542601780e323994b1e0209689081e4b1aa83c0ef2b0552b64b09520a89f174c1f4884093870e044e151c58d1612a42d547adabbe10fc3d650bd85c21c141ca91c480b70ce402d500d85c21c1485e44bb87264032004c2d9062d001e125944f0f6602d4003800909755226298947d83a25b12a3ac1bd027d50c635193e707f2032c15d827504e248f4016814f277550361d9825d062d120620c84812ca13406296859a996f1c143a789e107692eee5dd8d0099230e6451c4bbb996e2eec4318c90a81705b4ac8415389d6054aa01c2252dc94f9612a972ca77f616487980c724794ec6c53923ca7531334aa1539ba1c6575a9c2d85923294dde8ca86c6a4a71c3c28b4861884e139a0a9d18f04b609041fe87370d46510c92985472fd6054c0ba91932406) (q (ReplayFast.packedGroup 6 0x38c70b5455820a04f2a06c3c70a31234602088d09ea3059c0ad8f50931306f44c45401816e1ebcc164ee982ba05ac77453d1839a59aa405c035068a201c405881d2ce647329c7c29d21794d8e07c84e68f331ef43cc526582124992006c00d32b14c0e39982d9065d344e33d984a800b058ca328d130f82001441583cea5e706d4ab952e98af61474926c88127a250a291cc41b0a6a05d42bd522b806a4c0a911c6ed0dc20cc2910c7c72ae948161d783172aa2008caf0520386a250328b2c6eb0dc210a420e8546a2b7196432387590b0a13fc9ac514b8eb6167a3d6c411077e1eb28a1c6450caa11aa878c3051a9940be23a96090f731ee42ef500181ca1e3c3ce87af0f52575c25180a29f032c944f64e479c8e06947c043078e2e0c1c37a4ffd9ffa40bc12790009ffb09441298ffca047408c1259030a17b07c491180b487a3511c1e8508d821a5eca83cd6fd221219fcadc47df83ae151a110c2512b12201440387c70fbe088409c500582b6563caba4f7da6c600b27a3c2e124713a7e504809f156522164f981ab1109312e66b84b10952312a74bc7350a99389696d90052a324ba26d8d0af2d724c6401596dc93df0b5c1be8db12f5627ba6dfc1a3034a38924f9c9f31b7d3a567a38f7d03763a7a6e0cdc1038a06e40e18e949b8337040db81b51d2d001e14d8006a0e306740cd8e32858741c416181b51d3541c67c282c31d5d413e0b093e8a02f4284745843f2119404e7628475207939fe71084751cfd3cd674884751e69403e12882531ffd000e208800280cb01949509164887b10f472e500d87a600b27dcd15526d53eae37c985e9f2b0d541da4f8b83aa46dc15840bb8aee02ea7b6c30122293d7607b98d29eb30e14136867331760d92783d20520093bd633394d89d671c5c2eb8737284d39de0be8e0b81fa258a45bc26d116d380ea0088b09be71c5cbb54de58ce6635a6dac4eb0ac6145a6bec10d272535b602392029893057c08282f10251311e1088226845710541154b878dbe1bcc2884b7d82ce05ac0b68ef89483193c32c8498947f1954326849887db11d4b0387b907d928c60478095056d289607781d32b0a123cb754087809a107404349eda95a5b124bcc4572d1d255e0b59220921f03cc023818112c518a607f86c5084e13822d5c5eb2251145608996ce896b51e4a7343cd9c06452a161c1b71be50a4e03997ce84471aacc2840bb8af246dc9344055896a0e6402a851513d902860cd8f4480ab02ec95490f1096a0e641ca86290e761d649c7872d069e15d42b9851516fa064c80682930a063c1cbc5859f0142081c06b993501de03f490b8e0b065a36d46be82c3044601547a242239cee404c8078eb31f163d6423a93e880ab416470582f30446450c51283cd00aa3db40848faa85873c1c804904920e23cb483c84112285028687880bb096a0e64396978b0b3e4e3c149850325520d3c5be900d072a064c3ac80a107723cb46f296fd242e255a050c0a121e202ec25a83990e5a5e2c1ca92a9069e2df49c785730aea154c31493b3077246dc5128b1917f6456c2d583a11585028687880bb096a0e64396978b0b3e4e3c149850325520d3c5be900d072a064c2b985751f720b0c05081b927660ee4b7e91b72cca3d140d389f8814343c405d84b507321cb4bc5938f0526140c954834f16fa40341ca86290eb2243c2cf8fb91e8a064c2cf82c32d0615cc0cd94650f821eac51889792d1e2184a2a966501ae64d403f95250142485c6b68f5c946312c45414979a0260bcc82742c39f2a3bd41798f8a85271cb425a8399069e1c1428a80bb271e15d487887590eda1914ae192170a321bcc19840bba55243c425a8399072a18a43828759271e1cb41a793b30aea15cc28a8b7d052602ec3b686430c8a19249d695c30a321bcc9358d7d04b618bc03c89792c2207f4915849910ea166cb7e926d14820b0c51840bb852612d41cc92a90e5a0d3c3828b7d271e15cc2ba93b321e20e5431487590ed613d451f82d505c63124623832d017646dc43a81cf056102ee25a839906f618a45c380bb17992e1e6368b87167a2f4cb7c8c68988f0b94378825b065218bc03c860103fa5eccb584a3f869e1cb46234293869e1cb49c786290e0a1d6451f84f50526311e93599170de90a4e51f84b507321cb485e834f16fa43c41ca862905aa0b8c6248bfb16b632846668675188e42c4c78829319b531261a7872d096a0e6431491050f1247dc62499332dca21d478a832c947f12d41cc872d0e0a145485e92a9069e2df4806938f0ae615d49d990f10c521d643b686430c8a19249d695c30a321bcc9358d7d04b618bc03c89792c2207f4915887509325bf42cd926d202e28fa85ed38f0aa60d3c39684b5073218a45be924d16a619b45a890bd16a949369c78553096a0e641bd862922b609b42d58cc717ea493454145ab8cea16ac65d965117dd16ae34486750b55456e33a938f0aa612d41ca8629185230bc85ec6890b5712c42d5505580ea04d4a9d483d84d612c441e4e51ac82145a624c265324a3124979862e96df16a47d749ed8e0a15fc2b794b48a2b4aa425a83990c521c148ad94b1296600a41a789ed0afe15bcc3985150e5254b409a4a2597a62ef41cf8b6e93db12d41ca92a922b652c44658e5120aa0e6487886290e0a4e3c27f85750eda) (ReplayFast.packedGroup 6 0x27da46dc8db2f1555ae1ef867f2a1543c60d081a31cd9236e35688db21e154ee8fb9458889f1b8ca37844ea247069c71f4f6182ba05a47b04ebf8c86601a6d9cebf2a75236e8918db30e9a236a891cdb300de15cc3848727101e1d348fb87872ad6448c32883df2a1621d26d9c7270aea15cc407878703a233cc7e88db299e7194432180fd01ea33ca7cdcfd1065939261799004800f03740034cf39f364d624f9d4111d15203e40785b30a0227cc679480f93e61ab440785bb23ee50fc1da480f9c925e2c4f986ad2f9e16649e4908120da3ed48508363101d39262b785730aea27cc87d89f31c9203ec1d795631e9e0cb293ac915137b26f47da4e498e9a0eca4ffd2751c923f3a13fc0f704fd24564ff891514095a46012986a99e716148f690c093e75a442b689f309f21424be986ad19e65db48ed57eba61e3e1c7ab81c31fbd5f860bd86b6afa71ab467996910b7610a497157838a125daab48c9f319e63424bc185090eb61cccbb55459a7225a42987d30f1f5206f47a5530f83724c3a8f0c06300be15ea4f9c9f319e61ab42d990f09d2b05fc35b49f3a8b234741d697d30b1a164474a870f260245344f9864323c25bf4bf051e1a3c200943c386e530113a56be9856d0ae216442c68d1d28b25ff474a97eaaffb56349d5803b07355faea2c83ad2dfa5f4c2c897e19b8234dc50157d3afa65e2abebc48b31d55f4e67986ad28b20eb4be785992dfa34dcb0357cf884a16e4be6d33f0af55f060db8ed2a8b333cca2c85bb0ada1ab4971d1f725c60ee2a2cccf30d5a43c68fb945899e733cc28190f0aa7b0574745953d1dc15eb612991cea1e333cc393875b02f6383c8784e959d2a0b248a2579f884a139abc1c6ad0bae1754c76560794a642829c6c261263533ce2b78cf32f1540d67f78f3b03363eba69bcd371fed3bb67a18ff703363ed2679ccf30aea15cc7e8874d2f06236e2ba85732f8e09fc1dc48d991b62364776903499e733cc3a6961099e71d3402e806f0aea15cc38487270eb61e1cab586530ca207f49d5805507720e6c8a48cf3271a0894b0357939e26066c7c8578383a20cb2b87d70f0a0213d427f91430de95c3e68e970e9ea738a4b864ead9ea6071c756573f88d61612793c42f258539c673881a71e4d001e0af80068ea3192c3a842b7856e4a6c3a8545788660262872d0d321ca4b0aa24c2db309149d693a8e69033a3e7a93ac19f2e7d4396a8e83c4a03b35fc196500d8c8a195423342dd85ba449a7cdc4ff28913e0e8c0900d26793df6a8c95a91ef90b7616e83149ddb0a7c80e4e37aa3a4c6c1974e2f83463e0a56ed21f224d2b56a8c802c95a32b4456a84a515b936fe0d38a529b5b083c8724d37a4ea3bcc0ce8e2e93e705d47cd4885910a27cc6df8e371dd9342603b94569a0f36b46858d371a0e066c684576baed63532bb6c75b0bae1cbc885976b860a5c32ba3c2651d295cfe0d58e3c9c9339240d28f82ae7b2a9c52683811475236e46d88d8947f54fc51f570193fe12c450254258e02617a9f7d563065943c687895c2a33b1c4c2ea85070bde44d60bd9135284a35327cdc75b02ae1ccca3c40abac4202aa78ecf1d03363e6a755d19d1d563c028ced701035606a47174eaba33a3922585d3ef1d55294e3568b0b181e12a4529572988361012b87c4f708d144ee0cd913aae1b05ec96a444f889e372ab82c2d906355bb691087ba92d70b8c4b54211842208b2b75c68932795b5e38998acada7464c24c56d185d200b2557caaf07022ad2625cc4b19814cf699e802ca27752cc89d9464ad9f1994334980aa9b71994a6d96bf8e0262fa75bc045008600fc75b51cb80465f0277cc077045d391621491ca9c5b00c401a802f1c5939067208e449d573aac772815f1df12b565688ad497971ab45e784a9179559468c984949c83039c7204e459c8203ac0718e449c4f00c4019802f1c4d4a7620d929c9b833704b284def8dbe37bab58c64b31255a463998922ace70214a0056698c6618ac13097469d7f039c75f553baa763afa9f7c16327dd579e0ae978303e154ee075953aaa7b01f40dd9137217a1f64160953ca8135974016495192a21ebca0455638096095c03c497d896212a44be50b3a1663b4c7ef81bb1ed51f7e3ef854c9dbb039406c8edca7d700c4ab14dbd96fa36f287bc0e501d239327dfd1010f121e1c32189749e9b03a49f54eab82ca058c0ad8f4c9b8b371c6e286f49d4f1f043d595e69d2b011cb4849d19f2239744e8903a9d27012c03c4dc19b823a540df81bd1d25395e12e82630629390672080e101d2395a720ce4101ca3efa70ed19321ed386670c8ea701b2390270bce1d1c2e3aaa568c4b109522b4270bc0e501be385a755ce4501b23aaa70ec0e101d2036c70e565fab1a00eab28cf871d6207047ab4a699e963dcc74e8a691ee14fbe0b4815d1dcd03b602380ed00f14fae06d8edc9d7f4fbc9f58ebe8257058c09581f0a89f0974131831a9c33038406d8e188d7309b4a2746b7885215ea31bc6b90c6e1ada8b8c6650df245c2b03c09922f5563e21183c11af6183c20053f3a4c61bfc9f95513818604027a8cc4b21450d16129834497171a94a2147c382c63d421a2c1650f860d125c0c6ad2a262e2c5c0553b81ba3aaaa6cc4572b6952d6026841700f152ce0b181f0931305744c454ad81ba))) (q (ReplayFast.packedGroup 6 0xe6a534c7590ed60e64bb386f49103613c3d787c714d204ec44081091ded3cce0c083b8814302847db4ae595ca07c276ac1a71cc539f6bff8f1295cb1f5c3ec87c7243639f4b098ae51d3939f671988811c6936dea3b92a303cd1e3e44083eb0f99000629e879d00021e3c3d9882f016e177c76a4d759cfa069c7994ae58fae1f643e3921b2b8a04ea52ec1091a9e04ea40cd23f092d1e9e6ba8d9287c31e9c89b40ed99e230e4601881919d1029670786ad01da15941f0842914ba13ac0528b2516124d4442193a50e6a1c4c9bc94250de9029635680ed0aca0f8458488430e6a655c356856501da0f845849351274a03bc5728db709d66554a4180a52472125cc8d4ae58a5e14c407683e102fe655494f8b0901de655c052c51d0149297698093510c690f86855852f0a4e03b43568a5d0d5a03b421483e1231e14bc2b299571dda2b928c7c5310a3a03e4a28936308ba5ea423984832dea386469acd791b3235849fd8d3487c342ac07686ad0a4e14bc1f08a5da85e0ee4389943487c31594a9e852f07c2149c076837b314a2b94283850931ae5d0c80b911b14b92b9629685310a4e1ab45729483231e4c542d04ae595ca24521f0d2a90e1e5dac1f0553da1561ab42b2994f0a4e14c4297953d32af3844bc1553da90654f2caac0f516113e06c528f812ea55ea624297a8a31f3c9c8c7595182264e4abcfd42928ab1eec28cc7c728a90f8698086ad0ac613ac387876d0a32190c1f08025005200ac9d2862b04b632128c7d3a5231e18aaa9ec4250d5a4d8cbcf975301e654f2ca7c62b274a51048c7c25b231d49d68408f77038e3b82052c0a5309649d2052c43b137a653c7459043014a3b82ca7cf4311023ddaca3d23d0661000e0728002a1f311cc87c477f8d121dfa08bc6f3022d5d0e36f97429b7b058c6de515b8b82456a9f9c66b27e55a2e075968ab28b025c0cb53a98d3a4ea2a3ac15d28e93e4e3348f92a427023c909497f82e225fac93c6653045641e1a58d52a8e3056ca384a3f947e641aa2ac15b28a95b5e27696d6b1731ccc0d7582f82ee65fa774c1631dd136b634e982e84ab09546d6560789da62e299dc031267525660708958a4831a1cc7f4c858e6a4902630cc85094a31826f3ce8d0506406a6bacde7037235d2a12c2d90735282e5008a0b140a50944fd4d21833a3482a17d37903253866adc910881db649c07683ab0616142428395212b761ab4bac81e10b2a14bcbd498d716c6243ec52960681db649c1d586ad324e158c2758e19008e0604487943504ce520c07680790182236a70cd92707563864bac99051a3a13acc9386ad285e50d43898e110de9650e12c81969c335d4c0d98e18a71f0794b7781130059386670c90811d163d0c7fb9043271e3b82a9ece192a794e3e0b1938eaed71d64ca9976ab2830744822593da55202bac9dd2a916c564de323865908dd649e1dc81fd02aa159c2b18f9ab2374284c258a52b22f03f4272575983ba14c40f150518dae5d6280ad8770735392679d901520a239247b9579d9e8a5e7482c590d919610029cdce8b1e863b847bb939b110154f67fb953d20855ea607997a8b20f1954326849ab20b14bc29b81e4b2071b7c8ab53798eba4de2c7bc75d06da498437a40a58f921f3490d87b5014a0b0472158f382aa07929c7c07d271d63c675894111c995e76179901a9d4f039475353fda25e3f449fe57438dda1bc4bb54b6196c20b045d849f393e63b82a4bc6ab2f3a59e22f0d4970bc1520e3899482a117427c744843f211545be0378228a2db45b48b7877c9f673acca904f018c86192c1594a61a47a5d0a52eca610d12297c530990d14b93b6e07480db1db53bce8358fb3033e3fd2717d8f11c5e3c040cf8ef29c5f63c40d48e2eb1e33c7c7e7819b1f3d63ae7d98f4103363fd2c6bd00d2ed6191c32c8466b1ab3a247d9819d1fe9377699583789ae337740cf8d70b18b10bc4dc8466b187097474758c1ace23aaac5ed52103b95b468ff9178a90f1c8c43d4ac9a43e0e6cc5a96d0957b521c35a4ab78cc619a45a94aad95922ab45638abd1bca2adac5dd12f06613a86ad4951f02693a3e16e822e9c3f3a3c70f81a11d4162c69958374b15b3fe47db81b51ef162967fb8e8b033a3ed2c2fc4292dce18aa976c42530bd115e22b92eca3b710a48ed58a3af263f0ac4cc6df0665624e06f80eb1d89620632684f70a023afabe6c57d0b952b967da8f77036a3fda407c80f28752b8e21297cc95bf2b9457194e515bd61e607180e5207d235e46b8fd2a2473c9483891231ded617e07984e09dd738d40d38eeaa95b19943338a5e9ff709441268ffa9c3352b470c5851835606a4719553daa7a3ddac27c16302ba3baa161c2c31f6d612e7da8f4303423a2ac1fd8b11fa560c6623865eb05b47dc421582b85724a8ac14cd7b07861262c04d39104894c562149314a5c716440c9480f8d5a602440792e3039a16ec4ae52e3a3ee10a48ed92e2b0333d7c0de9036b02f036c0708e20b01755cc7895809901e1d34adb9807a3ee62aca2c57ff834e3972173c2e700593f5eb3883b89ce339c47eb57fd9fde36fe74181a71e75236e7fb8e8b214236fc7a1480f91b6203c2b786ad23ee10a431982612c2d5f4e0cd81a91f451e9e3d38912af9f2b1c556838515795db62179678a95b039ca5649f780ca) (q (ReplayFast.packedGroup 6 0x144a9cdc265221e5db416948b9a156166c45c859f03ba1214c845099a65650da755d0a71eee148484c48b9917242ac0eb859e917322e48554915a826433a45cd909122a22e42cd859f03660434bea953708e60ed4a8683b72fa21024bb3979093e7131c266912a9173043404496d90b3e065ca8c97f911723e0c1e983712a6e5ac248ad0ab0b3e166c0d981d908e6245421d939b1d5627ca9cdd6f532112456c8489150b3611cc2cf81d9036654dc8538f77213214849cd4915922a6422bffd671076d5fe6a8c95a900595ea6290878ead43547462396a08bf708c42fd57919fee429c7708f77213205ac06d81f10a420fac3ee4a4f8dca144224fcd7b093d28f65278a3d06fa2882bb5ca4b15460e1450e4c0f94a6303abb3d06d2e033fdc0d58e8a9e833fd40d48f40ace73fdc0d48f42ac875fe4525562b8dae58aab1fd7f916560e245e254938cca19a451053579556271c5114bc998822f241c38c0c94734d5c51c8aa30702292a55dc8ef3109245607c941490d701c4a4944ab89562aea095c2430659020e48a812a8103020c040886aa84f1c5ca135611a8a61f5aa00c0db2801488691087d693f327e4ae2c3a31451537e38586e721b9529e20f841907912dee3398b7aa8b7197cadc94de971b1de48f186930d2a2e32a2cc34d069601e2517c385071628ba9bac6f926e9456638d91590e7d503e2558cee9eb319aca77435990221e447ac435786b20d5a84fd09f1fe9502626b84d100f142960eb948ca13f427c2d490a4a763036cb3950498dfe53ba804c3e919a53cb6796904905e640229d4ce9914953d5675781c71ea9192632486510d8d498632b86f124c20de276dc69d09823b6c4b45379a8ee02b4b47808d09354dc6593809f18214c367a28e8d034e3fe2946d36308e25c4a91fc4d70201472e2c284ff2e953c4678881a71cb5463e050850331a9456e7db8e8d03423d12795c71b0f0139d67958fa5034239d280ad1f728b264841964c0f981e296a7b0c6790ed92aee63684a3191d245655d83a112293c3634e803885373a4414d8f0c9e4b1a647924f358cfe5b72792c4290c613a661d094a721924f0a4b2c0f312c906668e58199022650220ddce99037a06ec7674e999ece06fc74c449f8d3a127a775c2390659301e1a583b8976f30ec603887b176d30f633d8c3c8003102c23a80009db7592424c4ed5a3e258fa73fc047009a125a724d3b323292aee566839f157536fe9d883309a834e445d24c61885a5af2626d3a90c9221b261ec4710d8d0d5e1ab80788feb0a743fa40ed81da2eba5bdc66b16a52c2e9eb8e8a95bf165426e491587462dea095cc3d160e0e745dc40a5814a04ac35683a91a8104ae09580a50d5a245456f4ae59dd63d5a56fc5650ac64c04b494ad19daa3c6a48ac0a502561ab448a4a0b82aa60ea48ac4ff0e1e13ac2b2856323b6463cb49490fa51a0a9a46dd613281e390a440c585314910ce21980d08a6f0ab48a244abab8a31842548c4c8257456c05283a9075a04ac2b18567095614dcb7e8881008e58448db92f70b0a3fdc85090811f6a62940dc9700910311cc28e85851fee42047458ee1037e575c48a87b31f021f2c40cd4751eed14de05285670ac65d1c052812b0aca456c35685370a5a516c8ed45378d5a4dc48ed44ab825602942b1856722b60eb4ba38595103104ae05283ad0752456c25596fd0256584402385630ace46dc068808f0b0a243a095c0a509565bf41d6915b0a6e04ac29785a10eb65e0c2c288da8257385c4e58ad11fde42842a985031e7636fc09582eb141514de05284ab2dfa0eb48ad851d036648fcc8288810a621614cab8536910302941d698f2861f158c2b3830e8a6f3b8484c90a108ea4e6a255c563014a12ac2b397468143028479245058372420a255c563014a0eb41d4915b0d5a14dc29385310a5e14b4440875b2ea244048fb87870a0a615407b82d3048e0974bc18dc10aa614745858e490956159456f4505ace250bc2828470910314dc57285a089574c3425484ab11025e42572c52f0a6202941d681b303ba59c457285070a0664dcbc14ae5814a0eb48ad96711c2e14b429785310a4e10ec1d486ad0a3a2c2c73f8ae52ea6140427f856526f211c49b197130cfe5a4a572cae531e139fe70b930d15ca36fc79a81a71cfd14de05283ad0752456c29b81e50a3a42cc7fc90a321063de476d8f6128ea1f1c3eb81f509522b6a29bc0a50a6a0eb48ad8537139663f456d4537814a14dc1d6915b03c659c480a875d06da5e0cb8753ef8cca590ca4c515b8ace0294212915b075203fc9f7515b814a05d4024806aa26f1b7c1974cf385c23772581c64b22f125ae34486871605029635680a512d613fc36d86450bae1594c2f4a6985e63ffa4b5c0a509fe13ac2b28501226e1ab41d5976716124d4442193a50e6a29a42c285011612456c37a805d32aa05fc94f84ff19e61d4433f896aaecf10a489b817f03fa3f441d58910ab8b12c4630502ba0560a6414e8ebca00b40c47af90051e254cce999876687db10341f6553d9e5e39e40d08fa8887b10f47895435a86a54f40e181c51d3954f675281c71e9550d67698f6b03823ea2a12c96107354fee11d832ca6c7191c32c846aa62b0ff4a2d5137814a13fc27585010d5a0ee4a1a943f0e6a29a41a39136a31f1cd45345137ae8a) (ReplayFast.packedGroup 6 0xdec6848d8d0eea4e926c6c747057241c4839837b29765054c2785031b1941ce3a390710572613c83992a924ee140c89182b9327949de05798a4a19305ec94e5073a0e21d1c15c984f2552505483987112a225d4a839cd0930a60ae495494150e1e13fc28188d707321dacb6e93a4a0e329f483990c920e2547c24f5071a192613c3a391e1057241cc0c6818b06f64a8ca8c83b5076e5c04016917b2402161421892769ef741c47bd50c98e8e432466050738e8e330483990c9998a43246548d9119d943269e588a921625edc65f5073b09e0dec8394fed86460ac26c6d7e7035a56c23a3d8670e8e29f26b7c4b712d11d1e66280551ade1d74c9b87471fda363433d859b0d3a25a4ba68da3254e54fcadc4d8d9fda64dcb878747309e6294a3b968f015e5bf4056859b10da00946c689b89ea71d747a94fed8aea35bcc9b970f0e8e3fb42cd91cb219225a27f6c50309ea1c24c2797651a0e53526b7c0550e8e64dc2cd99690aea35bc4b491d52e9a10bc07b96269b1b184cc354d6fb09e5c3cc9b87470b3665a46b792bb13fd35bec9b984f2e1e1d1c2cd99690db20e6c6b78d371a423fb26b7c6d90e121a74b47976f28ee19144dc87410c265e0ca064d219b1a34846b759698b0a15d42b9896923aa465269ecd3d1b0565667918fd303363e8a652c7230e42329295dd6fd257562669418fc28eff32fcc4c86c90e461dfc611839f172d626665f93c50cca6264a775937ae1e613ccac97c7326d4f1634493c4b2bf5afc5f7595980aa5d1cc92c0551fb55c3eb878a7cae8f450465f570f80aa1d1c2cd970f2b6e613cc92950d2e8d64962c291cb2ce225a2ba3d48d2a220e6cc6083b6ae1f015465f8cc5228259ce66193d9871e2d428a0cc951b231c8c344877927b2330a6a2c34f2765348e6c88d45034e348a864c0f7212e4754ab04fed89f23f3a7e0d30d1e73140c8554f039e063eda788cf111f8132de7408f39034e3fb23f8ccb70fe122ae9e790c91155392e73e8fc29c6359cc8364cb7996e392c0d48e30a1173f4cbe98f231c1b140c8364747b09e5bbccac874108521d341328747059a184c8a091948e8f1d34cac99250aea613c3a084290e8e6564ba381e32dde09fc8db806b0e9a0ed4706875d05c263dc4e0970f09ee13d4845926d14ad38363a0805507365e54c2996e50c1e57fc2818e0d2f0565661a7984f077136feb778dbeb2af329c6778ccf186e2eb4600872510f5613e0bf86b7069e613acaacfd12ec1653e37a84f709ea11bac9bd2612b81407e14e829f203d6486ae086572b821bc41bc591b841e45eac82d17b29a9613e0fe817f0d6e10a47e88871085205fc0fe984f2bb23e6ac27c42902fe1adc0fe8fd1309e540c4f08055076650f41cd58f1901e32fac6bc64f0cb2126ab32c09f2cc963562c2906cb1331bfc65d5867901e497c65f5497a92e166a9ecc66527b1613e0fe81d1309d617e0578e1988ca3862c27c17f08523e6ac21d0811eee415c82192651f695036c3590c7281960ee97a8fd0aff303649f457cf8e660ecc197825721b15e660db9410ae2b3ba43e18efeac6b09341299020ac23605c06c8eb0ab831c24b6894d4a287014c1e59142a343610c8d055578db61bc437795c084bf097c113553797ee155c5f253b180ea01b4272504d9e6e413417890629f4f1754389942a9d373e9c76881c31d352dbe5b78f86982f305c7fc53498c42187c03c45058a0a3fe283ec07f010a388283bc47b0d861af4b244fa7838a3b427b4c085038a65c23b8c7712f9d3b467688fa703823da27fac513083e4d227e7c72d284d3d9e39698990e9d3d062118fd09dcf05840b3816d1dcd386e07180dd1c3509ee10a82a504f53bce77981b92e293bce7d381bf1d453ab6166966e9d1303fc36288608e871d243a186f496373e1c75881c51fbd2abe0db93b09173541426e4773a10606f47bc4771955e0df41c58ace812b22e404a8ead0ee20154660979b0eea1dcc3308b1b1de629f258dcb1b1e8241aa58dca9315163d9c54740959f9e42dc7e78ead117241ac7448b1b021a127c38b90cf012a47fca0993432ff12c6e8358b1b093d3a267fa906b2db23a240d58a7c96370d1c715449faa6e2c6caab43c38786127a839d38324653f3e9c18fce9e833fd47a081ab021a5c5c7444fcf9d5a22e4919906e928f02244a34ead91723ab402a8cc12f361dd43b98661198a32fc65d8f678df61a24bdb93f9117e0ce442c94a307613c5ebe587789d5b22e475690b71e2e51dc4ff8a93148e167c2cd81db01965e647b34f179fb63f3c833816b1f3e3b240db80db03ea1f5c3d7907327d93ab675688b90b3e075c83b859b08e63c5c53e8b1b068e0024a8d83b1065a0974bbd50779fb6075c78b907388e6166a58dd537071a0e3c58d4fdbac6a3d8e7b18fa5871e0e1c5944f6396be0e0c61c4ead83b2167a0ddc1bb1d5a3f6a78bd0671f9e05ac7e78f631d923c5c06d961103e93d9e0d98485091e41dc7d2907d1ece41cc290822aaf330e7c5155791868e5e640045635952258d450c445588aa619ab58c2fb1007200c3b156338e3e32aaaabca3707162862a9bcb5f15220e24601550d8e5a58ca919d5372a1a0e2c919553798062f0c1c28b1aaa1b2d7c1be8c38a13303e484c968ea86f4f845a948b9b2120edc45c80ff076a098caab8069083e)))) (q (q (ReplayFast.packedGroup 6 0x458415994770b365474c8847ef87be1fba59ac1cd012926ee09b93de91232d4424f8849a7ee1c8c3bc88bb19861e449ee47ef8e265b72134c269197d0a3e06f884927d909a607687ef168e0e5cb64951f031a52ec1cb951916a22cd41cb90d704d226ec5d08c5522f60b0404f875d31663acc10d8cbd051e2244b974b73adee0cda5a3c7ef168e03b25b0c2e1245257043969226968f0e5495a95192976532c1168b5117de31544748cba8fdf03b45b087ef194e32a45a3838f293222c492d8b7326c22e5a5b9cca9168e0e3c653828d043662ca3f7ccbf16c203b49b080ed16c248a43f782db06f60d1c9cb9203076607f416947ef8d121c8c5b98baf16be62cc13587790cd20b0410d87ef117d2dce391871707260d1c9d99339047a33025b0cc95197e127c6c844438cfa110a59bc6671211263e25294ae81db30a466280ed131e61045b98cc1131e03b43878f610b065e9c6098bc317de19e43ab82d70dfa2e8459b8c95197a1a3c28f915c966f0b348e090af04861204158498f998a2cdc076839929762dcc4c7838316a1263e0768399068e0b6418b821b19822d4465f826d18aa43144c787e8966f2dcc6608b372f4e2d845eb4be7992a32f444e8c7297af2fbc16b86fd197e1d5c3448c95197a147c5d8c8bd2f6d2d86076870f0e8e2ec439b90af171650c420e91f907fd2cde5b980ed0e1e160cbd38bd72f4e33040768b61166e032c6fd96a117ce19f43154be7a17218aa59bc59b09ba428c65f8b3718a92f5e39b80ed0b062dcc6608c130e8e2ec48578b8b2862107498c83ff0b36137478b83c7214622f45e7884d0dfa1e4a5e1c87b17dd2ec65b98cc116c3304c5b08bee96e701540764b6190f62e825aec72d069e1d3c9d986df0c4e582caa149db8ba622742168fd4931b1b8caab477fac165932076c0ed1851186e39b82432f2903b66618cc50c3603b43bf898d16ba0e1c6608c1305b2276c37c860d2d9a226c3c888f2931b26345aec67316a1263630d80ed070e1dfc6608c13131a0e1c66089db8df21d8c45490b123c632f24c6c6f90e8e1cdc30690af17161854a18931907fe0f1c47988af109a1e4a479d2630ec619cc5a94793b11a1cfc28b83392a4204aa3bfc61b01da0d3c92a93b32c1518963a3937e8c372e846f28b5087cb1cf4125816d05ae0f94a9140ed81da33122fcc16d081e23ca11ec6f90da903b665f80ed198208f461c8f63321d08f666180ed19820e1cc8740ed998a03b4652823d186e308c61c8c2d0d125ed445f88bb10ee1e4478585f9178508f611e8cbe8bf35c7ca1e423d81da330c65286890ef222ec3c888bf10ee0e1ccaf8689287a08c42fc8cbc81db1d1c0768c37184630e4bda88bb0f223c2c9de8bc281db03b46538ced0e460e1c11e943d0c1e090c67193c50cd6412211ec72313b630047c587010c1e50c467197cb1eb103b60768747277a48cc11e8ca913be300c391887b175e50c42cd423d8d121994307877f317e53bc458872313062f9c65193a3168d03b61a78f630e5a186c3129795046203b46788ced19d232943448793111d03b639686252c5e053c0769795047a08e411893b30c362d846778ca7186e333c973888f190221cc06591931c3a20443c88b5d235e10744c6920d030a471a5b0c72d0c4a5e54118861b0cca45046558ceb0e4a1a1c2fc98c910e51896076861b0c4a33b4600870119de333c3478ca529e22d72312d3b30c4a32a46748cf125ce320c065839b21e637ec5b0862316e52d86c99862f221e109c24b4625998a32949d98b610c46189436a870117ce2ffc9738bd701960e6c8798b73a36e01e40fe83b696c31a245b040ed8e5a1d1c385861b01da3314cab93c527661cb45b086230c4a248c0a4807916e6308c5e18c2d2d7e536c97388b10942307443b97ef2d8d2dce652866511a658f45b94b61994a1994a77877f8e021bfc5fe461b869e4ecc799877f025642bc0a486190c36443c0fe91c68eff183cc928cbf0efe1a34ba38b6119e264bc672477f975e1dfc5d84f8b99de30dc5d6948718013cce1a786191e664ecc095824302923e2a799c60f192a33146618cbf185232ec5d093c50e460e7c33283870dfe4c723a3c74729d263c43a34b2985b20cda3bad2fb11791d1e53e8fc11652613c3a388850a0627fa3a3d84f0e8e1dd45948f329f832ca43ba8747309e41d48c18775309e1d1c594907320ea49dc7e086790e1e1d641d48f610d6e140c0ba8d0703ba0784063898b04f709ec1965277a5525bf283acf331f82472cc5250738e8e613c6c64f33857202bca3b9109011a478468481dd03c605d491c859b28126052796c6f925e24f2a609c71b2c652ca63ba8b2929d63cca594c7750e8e3424c278f330eb21c3c7b08679230613d46c68b290d3a0ea41668fd92f66044ca50832c9653613c3a387751e66460cc20870f1ec2160cc298d8d07520b3468482271196140c15c92a32b96166cbad95d303aa3cb45948cc5073e2e82594cb29178659946094f2da0ea3cb45eb507182ea1ada7e0c59b231d3cce3a382b925463cccc2797e12ea53cce3a382b9254613fc3ba984f0b0a5d2c2cd8fc09b1b10a4799857a8eeb29f43ba90e920e11dd63a390710572613c839837b29761dd46c680af13fd3636838874720e60dec3ba94bb0572613c28180af11091dd63a3907120e6) (q (ReplayFast.packedGroup 6 0x2e6c64d83870cca234c5ce893512722e64a4786f9116222bc8b88eef29ca21dc42c884d049617e442a4b9b870e2e6c5d28de516a92e6e33288d317352f5e2c782012dde5fccbc288cb0226554a5cdc723047a2e9a530cb9b19ae2fa4063c71b2c89030606080c70e6e0fe41f993bf14c208ec03c4bc38e6e163c10096ef05b25e54b179859048208ec5e14a6794ce2e925e1cc63029e464c9284b8baabe63b20ffc72d0d46510c2b798730c3207fc87e4b13846250f2292cb8b28610a8615094e9054203b45898524937742bc4dd93ba96275fc45e196a88a4b2c4c6198b1319c20a840768c9f18fa2ea4391874717ae14941bd82012705149666e87232efa22ec40888bd109e0e7c137981d0da61c8c1a39269057a3cac118832d2f2a04dc39b90090a492f5e63e87232efa22fc43b8613113a334a589c0ed05422f5c5f38c35183630c45d0820116252f9e5f38cdf194231fc5d5869704de0e1c9e588b110ee2fbc666860d113a33525f7c87724b627542e8889d1a36335462f86990e6e1854c1982bd270a2d6c16c928b17f52f9e5f38bef172a37945a24bef870e2fbc5d08ba697df1c8c1c3839f2efa22ec408981d0d9a0e1c3c88ba11ae62d5a5f3cb891bca2cfa5ebc0ed054215e61008b5d069e21d42bc85771c912c4e1bd838f071a4e0c5894bc3868e0e6a5d0d8f9172f45549e543e58c2e01e21e3d11f08090a86076985d07ca32841f28c9f07ca0a8407683c71842326464d8387168f268c64e45f9b01a17e4b9349a38df264721e3cc2119360e1c33288d3078e2e521f2cb4719c22d1c15080ed19b630d41c3929907ca33544d0c6651742337a2fbc4a524810f9633296eb0ea6322c4d189a119261c9437c91710ec622c4457887710b2213428f972b0bee1abc1f29726968f0a845a38c7d17234b9c6694b8f8e5a4ef44e092c8968f0a8443c8b4718f24b9c6674b47add62d1c61692e718352d1e3328387151a588c9738cd0951b1c8c11e8c7a90f34a6407643c78e5a08041a790fb10ea4ecc16482cb233e1c2c1cd42a181da0a846508c9f193630841e38665070e234c5ca86890e6e090c64e871b0df245c43b182bd115e0804bca8f01109a21e4c468db0878f19941c388d3172a090ca1e83c685430a8407643c78ade1c2439496b9215e61cc01483c7263253da3a3cbf92c8a2ea2222c8bb0f22523a150c4450e8e33846198723151a4a9445f87f319b21cdcbca824304622ea41cf82a116b12a3664687372f2a1a24118824317220e7c8b588bf0fe60a845a14747888a4a646708c33151a32343498746951b1a243a3c72304021de445e884d17f23374b228ba910f262345464445a53211143a38c350e8e336c1c385f10cca337c39b97950df25ce43b18981916221647c98b5a8e8f1d1c60d92a5186230bc37c89808e8f1c8c1c3874719ae1be463c8693151f53bc3398b548e8f0e1c33288d30e8e4a9445d87910c36523a3a3c61b171118e65ee9645171d111694c8747186a4a643a3929904022a3c3898a8d070e2fec66d8c7f17561c0416b86651e1609bc45888a90c7220ec0c284451dda6294a909604888b15f462f842d094a5e3c222819d1b292a3e43c8bfb19b633345d596ad16b51d1e3a38847185e643c618474784020e1c39187470e26299c4838a8dad7242bc012802911960f1c1ea839b1b6202b43238b471109299e1c3964511a619945fa4907974a643c5d347478e8e21e6b5c96d502560094465886b0736548488488848e8f0e1c39187472c8a234c3358bf08e8f1c8c5d28b7117461a243a34847871a21061c38bc08e8f0e1c3808f5881db03b4a9380ed29d218945338a73151e2e5c546874707d22274954887914ae211c48347478c4a2e5c539874710812e8644e8833255921065478a8d14ce4dfc54886650d16330437c889d10e6454443b8791111622843b186b12d4e5c9a312c0ed0c4a47d407694e901da549c64a80ed0c4a2e5c3999101185232fc65e8c7317421d5c2e983e904de4aa44208c54972f47dc0764b479f664b74095462581da1ccc312924301d9189665f8cc30c4a2e5c6608b4701d92d461609170968f1be4a938b47291518965cb8cc101da18949918b5119851fbe33f87ee975f4c948ff8e2896a3199437c872f23b25de424f8b50972f1894076936f2a1a075c9d5479384aa0c6a312ccc30c4a03b43c98b97197e199466086f92a4e1cccbca82431ec62d1c3b14b978f263e9466086f9197e19945a8cba116a21d8a3c9c62501da1d1c9b346258c4a33049198baf197e330c076952724661d1c37c98bf17de22bc5cb884d2d7242bc27693190f261c7c64a4baf998232fc6618ba10df262fc5a8c8b110b23e4c5a84b979e162d1e458887717cd03b60768a7c91570e7c4554b358dce1d3a076c0ed1989246e8ba883b11625262448c67b0eba1a748ea842f12d2189c930865f2c160b441b78849a1fa0ed2348c75d098225a4b2792a704ee246a134c2990d2103b6076889104d221241cb94ba9093224407693612ce621245a849df89da4d0a424c8491929246e01683d30ea109a61348891308203b444885850e8e0e4ca8f891b168e0e3c85589df16692d1e9ec8b5e923703b444883932a3e532c9b085850e8e39a48358c51039a212448d8094912309a40769183192a03b41348b51112209cc34f91b9059a) (ReplayFast.packedGroup 6 0x10ae86898a9167909a61c6838f162d04864f780ed0242048c134435b8afa5f942b7870906b6173c26a84cf21fa0ee4b2082c9259a18ba134c269139a327c05d85f92fca10aa2fcd1df23462fe45ac838904e6338463e8693250e3174056809f0cea17e466c869f059a46e4159947303b254746698e5b1ca609f44ed45f9931e3a342bcc73723b109a664f8269139a15e2134cbf918fa31742168ba919c21a4c94391a3253202b45ac83892d7a09ac04f86751996246c2fc860d19a6174cb8d87a10fd2454413497028bf32ea45ac826b0bf1246e34997e91a3246ea236c4d30cf611b2090c0ed13de0484091c201272d04864f780ed0402048c5fd89d518fe04842bcc579253210aa090cb5b21a222cc3ea88b10ce6468c1c6875318be02b4216809f1a4e439c0908baa920f1a7cc19412393de03b4483812286b71ca42be856f0c320d6cc394907926e1a4c100890717ca2d145ca90d104e635ac458891b2fca0b3434f97f12372313c15992dd28ee027ca8e8e4b1a4e395413e8d1a923724dc4838b951356246c21580bba3be54340eb80ba951b4344b5f8b548af315e426982010afa4b3c2b88429232a60cc603864925863c9249bc693168e241c5a28673126e15e4b118c9c926f2f945a290d1116221647c98c9a920f4a9445d879103eb2d1c9af93dd1631048e0768bd518de2cfc5ff8b8921a222a485881232fca5ed463c40bb869e02ec8d84123920e03b44f78b3f0ce64c1c45987d5151a2e24100812186be06cc8d191df015a06147268e7903620e9409181210fc224dc3eb8e3503ea0754c0b4bff8d2a2cfc3398c6f0e462f54380890729dd2ff69ee949916a92fbe9ee93cb27722ce25f0d3cb26be2fda5ebc70932092e4e606838916d92d0e5f08389168510ae2158b4716b20e245fc4b47871e0e3458c442b88562f9464f8c6f19422d1464d96bf168e199434588b11932216455b8bef17292adeb5f88b1134321647c9442b97ae10ac6708c7f17f62d6c4d086650d165afc55b88b110b23e4c5f78baa88571a245c992a5117e22ec92d887710b21e445e18b5917f219a444e8ab708562ea45f7c27323d110ae146842b0436434c6654bc38d121994785962317ed2e4e3448c7d18f65dfc59f45f98bf2241c5c992a519c20e3c5ad4b93917e22ec42c879117262d645d48c5d1f1e33625c9c38f16ae4d6c599490798fa0e3c59f45f997ae2e4c2fc8bc32d9e1c8c4838bef254a53bcb1188bf0d96346c62d4befad9e311459f87672d565f725f3cbed07122d3248dcc9f168a0e3c48d4bd799ae2d5466c8cdb18f21c7c37c867311f517e65d58c7f18be17e45ad491b993e31bc5a28c4f1236326a4c7d6eb131e1c9455b4a8d988a027c59f498fadd62adc5468ce118fa263c62e4a8d951a268463f4a8d847a2a344c78c5a97731be45dc4bc396b22ea463e85f918b92ee660587011a092ade6688cd517e65ebc66949ef87e60a84076858f0afe4aa48a6864326f263742c782010b921786ba9951131490fce1f982a10bc203b2381c669058209ac14845e18ad630bcc6e92a9256645343308c1b0d1630446158bc1164e1294381821f0bc10fce15080ed23de03b415083f30ad6336c2b5805519ae4aa49598c7931f21a4c45f8c5916aa331c2e897b887e703b415083f3040263749598ccd17f627bc5ad43f381da0a841f9856b0afe080402a98dd255245345dc8bc3156e1c6c64e4bc38afe15ac10092a9229a2ee4c6e8723156f4acc55b914d25521a242bf8779117e21645e198a51dda64ecc5e4bc383b25b6494d9753057a544435a84a124cd2ee62e485cb0ada620c976929a8d2f326cc208be48bf31294ac343f38ad615fc100805531ba569495492b306f60fcc66b85f9191e2ee46368697178517e638d8ba510f62fd21f9c5f91726317c1f98bc38eae31fc5fd8b5b18c233322fcd081073e0fce5b88b0d13de2e8a00acc45254a22ec4088b7f002a2f32150c5f918660a84a9383f2977f3f4c736819d1f45211e38b8846973b3a2c83681ad1e850fce07682a10bf20fca060cf0f257a3bec0604b9b839253ca5bbc37f07062c7a49ac6e50a2d0fce1f9858f04025fccbc296ef30a6232c0899193286240a21f9cb770b1e080449a40c187e651640604b77a5322ea45bb893919c2336448f8c5d073e199c8b682c116b12dde5d48bc319c2327c5fc87232c8917e615095270bf1299e6d692712c9e431ca3b875094c31be439e45f9854217e407689398992163c10085cd1cfe15b42b89195189a301c925484786ae1d3a2fcc5f9054203b494c8c35108e30ba292c7370a49211e3448847185a2f5c5308b77184e1be46d5893922e5298699a838f14c22cb437c948a94c31c8445490b12385211e33282010b1e2f0c4238c27177e1be438d838d14c25afa423cbc30cca08042c787231862211c37c949914c322c44578859109a603439e8553303d24d625f97cc8bf30a8449a88790bf124d607682a10e6e149443c8201126a328466d8bab070e1a3466f86f90e3e45c4c5f82bd130322bcbe283b8926b03b45e187370a4a24d453087370a4a0e1c33288d3172924d65e187370a4a1c8c533872304021cdc29283870cca1a24469948f174e22bc37c884d22e25eac39f45f981da2f5c2fc893492730a64777493599b62eac1c38cdf0df22604c5f45f99766))) (q (q (ReplayFast.packedGroup 6 0x332211bd2b5072a546411694bb2eca2d5c66488e918b5088e1118237168e2fe211bc22300ce1ac40ff8bf717f2155c3918f2c8447088c1c6838916b1088e369839b00ce1ac413881ff0e46088c11b89c7098220f406582cd2eda1494bb083e30bf6334a11bc5570b4e161483382b9015e39a448d886084470e6c0ff82710aae169c836906f20d2161468491e10572140c21782372d42493c0c09459253a12f411146d380ce1ac413886fd03fe155c39186d313ba246c5d486950eea1de248dc6fd0aae1c8c978935e8da7019c358827103fe155c2d386d3085e1bf42ab893919b25ed49f088bf1996216433f8f07123524e62ab872325e22ff2369c5852eca429c2f081f90d6d09c60ff85a716ae0e2449c839b0da6032cc6a842f13b6335c16691fd09825d8413882230fde47224edd33519b924e65ab83891272335c4ee872316ae337449b8ba692735ed445d87912d7e3372358c6b125522fec0ff80670f4224e2358c06703fe299c5fd917f19be276c2ab87590972169c0608a690e1e1dbc66d8c5f0d6212c45d5957f0d565cecbb48ae31cc929a62d38a690e1e0ae40578d0922fe2a3434e8f610a0638cc58b912330a6089c72a82f31cc60ea46c64b17875a573401c4a8d8b4e0ae40578ae31d06317c2588cda94d3337c2ab80c11d0e5b649eb84cf1f623cfc7f94a6780ce07fc2d387a10b0a337c2ab8a670736419c15c80af018239a2533c1ff0b4e5d942c28a3981823a2a4edd8392b79275633c97a2938f1bf49af89a1915e263e42691dc9273337c38f85570dfa1cf444d87910eca3382448cc21172a031c64e442b912230ba11bc723085628e411b8bb688571c8cbda88bb0f2224e45e0842b070e2f0a49cd7b511761e443918f0b085521264248c2f17ea1c8c448d645174921264248bf70aae61c45e648498e461b4c2ab987118221d1eb228b7e8da71c8c6189645174d08de3698bf480cf08dc033874723aa01541cd89690c4e0b44b0588488e8f1d7433d91d50d3a10bc93089691122197c168960b04f24424ba5974d0a1a448a033c747193601543a380670d122f9464f8939290a22a4858852523c6326249ccb4517ca327c5ca870130051d1e11b874700cd2486384950d069e2d84a6a937f2a4257640eb84f51fae49b23a3c05512724d34490872319b22d543a3889e92730154bda88bb0f2207d4bda88bb0f22248478580cb00aa2d64c6f8ccb1bf65a84869492180aa1c8c490934d174a33645aa89378d2a227a490d7b511761e4402a892103eb07d45fc4921af6a22ec3c888bf10b20154785891b96b23e4c5d448a1a9a23c9a449d3d7099e3bb211bc05503fe169c2c282370736228444993d7099e38c2450c5a70b0a1fa483648939d1621e65e6809f1631218662e809f16b120f65d49645186509a61348be68fd71fa45bb8bc68fd30e241bf838d165d001e81690591dc6001c7bc47478d1e149466746d38e464d7c45490b1174a5df4617442b8e8e30ca11bc5a70b0a0b848d1950d069e2d845cd80ad2a42075c936406783fe169c25c8055046e1b64033842f23aa13044b4964f0c4e184c16891952c1643f4533932b2e965d3486391cb302a14340ed818280cf1e845fd87e9186a33845ad8c5f04da10ac36980668fd3338421588b124b62d6c62f80c10da64314145826b057a45845d546d3843e187466642378da601546708b5b17f6336c86888b110b23e4c5d580cb0d56380c66687ef21a608dcb5046d380aa07fc36987a10b4e6352060c0c116b51b4e02a86d307351e865c989c7071a2c82369c1ff0b4e01542c286d322c20b2cb7e83ad0bc22184c8446d386f607fc5d586b196b6336c41e8c5e8bf329a4818457788ea0a3a091c123072a27ba267c0ad308e02ba176c4ef29410a36a258330847f008c3f741ff81da048c8df89ee824702eca938120817703b44f781230175053e34e947724e24de2060c09f18bd02ee09089ef01da08fc076812113de24e4060928719c202ec0a7927b03fd053e49c80bb029d07fe64f8cd919ba2fe45d48cd316b21bf41c48f9303fe222c369851e829f327c66c8cdd17f22ea45ac87230dfa053a11fc9d9047d07fe160868d0cd21bf438f94b90d62222c44488930fd60bb4146414f829e268445040bb8b1e0804b7780bb236221d40ff88710aee095c6bf8245241e125c11ec02b0805030607689ef024224e426792990182335c9a686f90e364f2c457884d029e08fc3f48bf4818303b44f78121253224e426780c10bf209a4c5f88af109a09a42fc8c9d17ca1c6c0a7823f0fd1030607689ef024224e426792990e4603045a3823f0fd208f45fb423f8b1e0804b77823e899f21e409087a10a4a133c5cf8cb5197209a45a7868d16a1133e4f780ed0242030466b934d0df21c7c26793ca8f4327bc076858f04025bbc3d0823f9ad6032c8b086ab2aa60b24879843518c6126a060c12113de03b411f80c08fd32ecc48f916315191e8666d8cdf19aa2fec5d58687071a45c41608b5a8bf31be43808bea847f163c10096ef1ad6032c49096df047e06349c783f91c3903060768665024227bc06086f90e3e1d84267c8af109a053e2c782012dde1a8c170873730b21cfc19c832f066208ec1208607029e318cb2840c18b1e0804b7786a3174e2fdc78588b124b62d5cbef80c118b50486076985d0241) (ReplayFast.packedGroup 6 0x48c11192a900b5088e1118bfa83eb016c09181f5085653a48fb805519ae47d402a92a918621d5c6688c5b0d722d5a215c05b03ea47dc090812300ce53a42ab85a7079b4aa426e83cd0bf6155c84e9729085517ee2518c588857424c1f48cce879b12a4407909c83eb07d402d80550242048c2d380670b364aa426e8f510aae088c5ad844318bd088e2ab8e05079a31620fac05b2306016c090812300ce015495482230c1a07d466f869318b630c42168b571992190487741f5a552088c2eb86790eb21a64b9d85a70b3601542ab86fd03ea381425180c11d0a604c7404223a55201541118c5b32023342111c5570dfa07d47028b5b21de20dc41f862d19a907d69548c5f0cf2533c1bd92a90da60054608412380b6048c95480550242019c63d855700ce53a462285a718f2137440788008247019c5ea805b2552016c091812100ce07d438f86fd0aae088c63f8c1b2c8a1b4c5c4422380ce31fc622987118f107d602a8c7a8247016c03392b5072a5464a5d822d2eca314a090c05b02465694076405b83ea2f940fa8bf903ea016c0338121044610ac2fd8bf717e61be4b9291dc8bf7497c3138bf488571a84397950f24862fdca9b8fab17e9088e0338bd503eb07d464f805b00ce07d46378121085653a464d41f580b6019c0fa82230bf60484348989d0242337466986fd0aae4bf2348c72f2486336466e86fd09525fd44c7885e8bf7497c3138cd88447019c090805b03ea4d7c45888770856088c92f91f7113a333a111d4e926be22bc426822319ad07d60338c7d00b6019c0fa812126be22bc42685fb0c4f203c9bf45fb98f6088e38f855714c107d6a748c7880b7016c5f2805b17f2016c0338121044617ec95288bb0f2207d22fdc05b17f5088e5f1872304462f742fd8bdf0df2155c39e889b263e22622fdc5fb115242c48f1861317b517ee997861d17b1088e99a8143871e2c5202dc143193e019c090805b02864d7c45888a9130621648588ca118de63e48f18cb316964e8cc938caf0c1a335a0a1c0670242088c0a1805b18fa4a9445e884d19ba1bf48ee4443894620e4877422399c2050e02d80670242050c9af88a921624a94380935f115e21348ee8c7a8287019c090805b0e024d7c457884d23ba337a02dc05b0286327a10cc39f1daa60720a1c05b0432050c033812126be22a445990b121ea1e548f18443135e088c3098b9916ba49542a992d88447019c090821926be050c02d88a9216231bc1c6822323c61a4c6588665095216bc9f781e9057a0e6c1db422380ce04849af805b18de22c43078223195a380c5a4444380ce04849af88a9216231bc8f18c2d0856184c612442ba6be09c6458822390b2649a02dc2190286019c391822318fa09c461996450c26016c33d8ba9059a470426b842b008e012c158442b8c4e1dfa138cc7d1722183c66c97b51996637c5ac405b82421c8cb22837f05ae088c1388c6b170a227416688730c3a0e6c59d87fd18ce016c1d9427184e20b348f24271b2022ed2111c7012a9a4d7c39188a92162478c95282230c262e344ca960b24a9088e667860f1682380c643421999423384033812102862f2410c8c7f0446187466a8ccd24c65c8c4584223979231fc66d868b0952536a10cc6130e022f243078cf70ec622c442c8c7f324e336a0a1c067028507fe16093ee828704842d3859b1c262482033d52700cd032e4b482d1059e47543ae92612c9e09e4995974b2e9a474434891ff0a1a062c17481430239019e033821904462f940659183194219e44d584431121032e5f28ca103fe1a045a29147193a326c44897b7019622fc4c185251bf64e8cb508c970e1a42e20ffcca103fe327464d8dbb189d09a6c6f97b68447088c10c8067194209a45a28c9d0e3610ac2608c9f04e2227c06582cd2eda1a3cbb08c990c1a4722215c1ff04d232845a28c9d0e36169c215839b31a910ae4ee8271993e24dc5ca42238432019c650822317d62fb44988be8844708640338ca1193a1c6c37e8c9b130a327a10cc0670d62088c10c837b29d607fc138842b06f653aa215c37f07122d5c5938b550aae4ad4a1b4219843207fc03386b104461c8c215869d0b4e54dc954867910f25dbc7438e6d1d162c5c28183951ef62f044558d8d059a2dc2215c21903fe019c358822304e32c645fb953717ea1a24bda93e130e219a445f8bf1179a21642c188a0846f1c3c7b0421983fe019c35882230e46169c11b85570dfa09c410c869d0da64aa433c976f085617ec41e89d526e2027c3a3483da60243fc3868679162e140c27f912330a65b72369c6790aae470425088a323b917ee21586d32c8a2dfc5d1809f0bf51b4e9b88c2b0bf73a1c10f8d09045e3952215cb272c8a2c3210cc1ff00ce1ac41118271046e1b4c0ff87230bf610ac5aa80cb0a4a37ec66796a123c6086445f89830fde4e8c66345fb8dfa17ea369c1ff00ce1ac41118271046e212437e87550bf630bc16b8525199e1a3c8f1851f117917ee2ab87230eea5ed2138d183256a0e54a8c822d046e52ec2ab976504e231645aa88e9198d09c69f0987118ad08de11b827119ae1c8c33c89c9186259145d38443859a5d848e0842704b621b4caa936d069a0ee2138d7b504e222fc42c868916ae637c334858311423322138d7b5117e30c45ab8c5b31be09b438784b10886)) (q (ReplayFast.packedGroup 6 0xcb412b91570dbe4ecc2ca858b2ea20ed40fc81fd10924db2231c3df0e26145a19dc50d021a65142354001802a05541dc8015000207f42b181f91f35000600a847107660ee40fe8a8d327a22445b081b3039a005410080a503a6024c954846309fe38b402a8cd70b2a5d4468084dd03a20e5428e953d087a18b411182532d1612ac4378697073e0cec163800132161fda533cd7b24a527767a18fb5034641b24edc0791093158c424490d971a40fa448c01513b60ee2299c5a91e7e3ec2294c7590a12140cca98b1687b3352c6bc819b1b3107ee5a78d98812700540aa8092819713ac2b187df0dae512c6da83d90b09024e4488015019607ec16782d1012607e41d6876f0dba497482840939122024c486801487871a5415141fb8196005444883b903f207f404983b3072a072cc2681fb14ce096c48840cb812600541e1951113ba013420d80cb15c64652065c093077222441e189dd002a14cc29483b324d2013420d936d0196578c12381cb0d5a06cc2c287f5a0863b8474587f52101032e026841b26da072c33d92710c2e100494780cb004a17644ea875d06da63dcaf0988093bb00544488d86915740ac81b9021053e3b121e1c89108e200520fdc549009a1b7427593450a2e152c20b8735232a07ec4ee934907852246049801503ae07341dc83b5059e0b44448839511565444533cae30ac6400a455c093039a0ee400a83b511220e5416882cd059e075c5338093002a224433c87592ea24464275870f1155299eb528b992005224604981cd11220ed24cac5852ea524de29696a5221d206640c908080033dc47b78e9d00023dca219c1a71d0907ee2758a671629032e4b4990c812700545c282cf059a0b445c8804728ee024c1d681f903a6073c9b68995019653ac5c940cb826a158c010854907e20342049cb851722011c16780150126162c0fd924503c1024e5c28b91059a005406587590cf22dfc9be815531ce388c34c8092819700545c28b91076a51dc1cd8881008e49843ae9477059a19ec06580932afa1a6435e985506f210cc37386f3126d2e6e3f48bbe97232e1416882cd059e00545c881f916fe0554ab18b998c2a248a5c9c7e902452e464308014970b00545468b85002a0ee454683b303fa07e43b48b7f13b63f447a08db4971b40f4762903b205e3e425c2d9031ec12dfe488801488c7118c72f4b778c9649225b8c69d2cf61b1a546c01504b249624eec4eb0a961cd436e854912d2277428b841d15192d8600a83b9040207f40fc97510b2a07448ab86df109117e680285f91e252d767a5819d1c692d3e6bc819d1a552d2e207841321092d1695484ce967b03dc59e474789d61d1a56acad5032d243612c890c8a2315346bd8510967b1a44b7f4b2f802a096439c815503c2232c6df4b218c0e5b9258bc52f2e190fbe1df840b2b360fba58ac6dd26892b8e2b396a4932b0dcc373837504f246d4a8181e7132a0342231ce7508c6387c1298f6932e201f471e49c78bae1a644e3488d911a1612546d5210a06545c97585488eff1dfc78c4a699a7e4382533c9dd0dba145a4eec4ff31b1248e39c892293b75854a8b49d58eba5d3a4e3c73904b25c4a4d7ce7b034e3cc23e1cee90f8526ae14e92d2932b5464ad4802d09e261f24c7c549009a479a4c2c4692df651dc78746dd8dae1b742a546419cd219047cf4937b2ce151a486c8cb02aa1ce46df4151adde055439c81508f871f0cb8a81611dc918063008842907320e4486484190823fac2098fe0908310542088fe28fd736f45be8936886744fc219846b00e24a3a0a8d8a702a11fa63f587e9108122667e688991f3924e6038806f2c0e1002238c73912350ade23882b688675d24219846a926f3f14490c16502d23bfa0a8d85323ce05440cb491b82aa4f8c8ab490d9e3a3f2a455c0750c13075c2ca858b0e72096419692df124a5c4c46586090801228e1a5834d296a2492450d56d1b051226abe832d091224921bfc38906fe2c9a424c4eb0e722494c5d88490a2d22660ce8e669123005443cc259073521860aa81dc842734cc1098f34909344fc9fd94b4845716a4115483da94225ba255c4ab281d20e641c819f03523bc241ccf7f03463bf2400c50b08e11ff6812905b053e3b223bfcfc7034e39823a3d5210a06152a39ec4150f3d1a5e34b8bce8da7106427246b9adda51c2358cfa11e42068473546978b4e2f2c5e8442b8a1e10aa348c0f71c3119060d08f1e8c5b3c6c7cb81a11cc5048e0918fa28bf72e9c5c48ba5172a24345d1442b82ee4b521e6d4b704c219fcc184123a1e23c8a090c24b252502a62cd906e80cf473402dc7cd210d005602d8121002a15ac3124015824253a4090801500b6019c2d3859b2552460c02a86ad0eb21a5c6378c4f1942048c2518e8d1c26428c44880f9015107d695484dc8243016c03381210c4a46fc1f9412180b64aa403380150242169c26e90a303ea088e111903527ae4a42111c1cd2db25ff20fac5a700ce137400a8121099e3a0c091cb45013e313a090c121188612c463841218952301200ac05b00aa07d45fb805b044619e40fa80550242048c033870f23064aa4a678f6129d20dec2d3859b25560ae41e69837094647045e9801517790f3615c8503015e60dc74a8cb68447016c11191f70242155c2d3812300ce0f32111c12103ea) (ReplayFast.packedGroup 6 0x48c5a78b7f16c22e141cd8001171a03f4077859f0b421d6402e884310d664d435183fd0e1a126421a843709d643825c6c00102462dfc58b4b858002064c43590ff17252d865a7800116c22e0e1cd867910da3c225bfcb4f00da04d4277810f16fe2e0c1cd870f170a442c4214ad99d3e2b625c2cb4f00da04d401080292a42017400088910b3d2e0e5bf8b4f00da04d40878027077603f40778b832f9e00042d0859f061e1d64a67870f0c8a444c4dc4b8380da01bc9a090d310d52dfe5a7806d026a043c277952100e200045b0839b0cf21c3c4368f610b3a16842818731221618625b0cb4f00020eec48cd4e909af03f432480ef00de01c42d0859f10da605433b891880af135c33d864900ae30f2279d4eb0002064c2794b4f96c23d3c00093512a7600045b09351234e3d3c5848b4f0aa300042d0859f0aa218ca5a7c123169e00042d08b6116122dfc7a7859f1e1a11f45c0c4eb2c6d2dfe000819307362e4a5b0c001169e048c58b4b4f800234ec1dc4b2f8c5659a4baa9515163301d49a049358dae24d258bc1932245271e8bd84628247048c8fb89c729d2210a4e3c9c715a364f41cd4aad8db656e24e3c00107660edc4d9c0f52f9125be3988d692235048e00081930b42167c0919351305e03d4be48f4f27ae57849958969085e008c113892b0eb21a0488e97b10cbe1aac491492ba8ee00041cd87e913ba378c6f08ecb1f463d9492784652b7207043558aac824700042d083b7073624ac5a281930246558405780ad004600840458eed07361d6400085a10ed647cc421492b9e1a25a4b4748a3a87e118c315422f988e45a4117483d82ae009c08a94c28c83099cb33461989d604d4975854c8aa313ac1bf44f38b0a1fa4320437f87fa3a5a0fad74b0a1a5d3205fc483213102d64a5892b083a01a2000c0bf03fa000200acf7d031a00b2000c00102fa02d400a81550e720d2c0a8c4eb2b4249742a540bf817e05442f080b509e6005205fc1510a06005400080b503ea0dfc0c084f30aa20e543b4834b31e635b40aa98a703c25bbc3ac84eb0ac6400c4658197017e20f22a8c015016a110c279d47731e507d600a8001016a05440fa837f8302098c0aa873904b207840f298a701e24974279855083eb00540aa81f5002a0dfc43c8c7486ff02d40f041f5816a07920cad5812b1e24aa0a8c015016a07d40a8808f032907d60fa9123016a54840f041f5816a00540fa8089032b055439c8259032907d605a91990029054600a80b502a10656c29898e82a309640a88860816b005412c89b3002a162c2ca837f0002060405a81d9039a44542b181950696400c30c81f50752110a0fac3b7020207d41cd4619802a0dfc2b18001030202d41a5900330a6097c0e6819503b20b441db810107361d643878679138e3d8427f942086ff005400085970b16165405a9115039a07640ca88a307360ea430c837f2552595a30cc00111460e6c00a85970b16165405a98530c3124e691f900300c613446878c3c8c3319e43ac911509d60dfc3878619124a271c49c48a3800202d40e68195222a110a30cc4eb24a64aa46bd8924832b59c4b6c83b702474aa41cd40b5802a09640ca8123016a00542ca800100aa0e6c44281d103fa18620cac015024600040bc81950eb20e6c3f48de28247005412c8122856f0eac89141678a123d4a091c00102ce02d415b83af0756228c09180b502ce0adc451800107562e4a451c015000207f496e801b0ac6516215bc167016a448c05a80150a52140c1cd89fe82cf005412c82b702ce00041d583af016a25bc091d0ff29fe048a1bfc4eb1146494a091c12300ca0dfc58c496f8002059c15b83ab016a2e4a15bc167002a162c00081fd07560ebc0e9817d016a16542cb92dd09d63a84014802700360084a2c8925114625bc1fa84192dee4a6c15b94cf061f16143f4906c82cf02d4891801504b2005400084eb25ba00a400d802102ce1c3c3ac830f2f624382187d0e126fa25ba0b3c0b507362e6a05ac015016a2c5c00080f52bc2099c18740b5962e4f5c9548001162e5784011825f01ea0eacc5883af27ae01ec56887e913ba10eca3b81b332c61184765905d1e4640cc834900720ca417c14e80df016a059c20a824f2cea1eca58bc01502aa51dc0ee4b0f8fd26562568d4770002548496e80212bc20772546d42b2e2d26ce1a780008c3326cc546861921f92a3639584eb2b021594bfb49db9aea3f9a382c72b0e0a49f22b4c9db0ad23e1a4edc19f035638fa48dcfc91f2e067473148918e72651a437c0e92c1d182630496710d2d1fdec268b9c8d2f2b447e44639a10e438c6ad4609a5023f22255d66308851226be981a31f0d110e46b8223b0a239340d68f048127584472640018126000400a822303f207f40aa8739065a246c2b1956285cb419474181a51f5d088e597809389121fdc1ca8001075a01543ac80150b2a162c049975109d64aa438796fd09ba05541968d7f03ba232c44882232ea6312c255886f0d2e1dac38d964505ca01c41658609170218e42a98bad1706110c5874891865a1ce429498bb124a01d41498243080121260cf8ef68913005412c839b0fed0b961d68155065a095c8ab86f30dbe0b949d985950b16122457189da8913055491192df0e7216542c581352f0601d4244860903b91fde000801502aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c00980010aa2469c9a883ad075662d48ef917908aa48345bb455180260e54000855110020ea43fb48018026015cc5a83b9059e0b34891952108a91fde2d0876992d216122d1c4852561154602b98a4851b2dcc19841bb812e064202bc0570de2195c0098371072a1d740dd858522861934371800108761e1c02985a10b3e11cc23e851d2b3a37d20ddc1bb309a34720ddcd431319015e009800100ae06ec3b491a726a20a342a892b50c691546009805703761da42d18001051a4d448d3984d24ae16143fb855101f6466c10382932c764b6c2d086df0de6228c71247f782fa4a7c86789450ea2142c7a345a38fee37f22a8c0570765050e5a1838d02850a36b59883524ae1d7430c85510cf6168cb2e85a1005a10bc71282e91bfa0a323fbd7d505d24b6a3b4c01300ae06ec000876910021fda451c45f0a2d200685f82932232110a3fbc057076d1da6b59883524ae1d7430c85510cf6597401682e906e219741db8ead051a168e33d91f72c9607d4784428d8b42167c260974b051a60522a8d1830b09135e07e911088ab0cb4a8d824486ff2ddc86741bb80ae1fdc0dd42adaa4262e20ddd76700af004c00083950376469c9a882ad00ae1614b5987ef0c690a36285911280af06ec0098057000203bc584897f075661341b6828c80af0ab40dd800126a2469c02b91f70c65015e15681bb07560eb400091a7309a004c1b6836f0eba420482b837f214e11540b6853d1e863a2c8218ee1214200c476e8253053a10548e689511356215c23984a900ae156a22ad659322e10bc22a851286ff469cadb94450a5e0cc2156c01306de0e543ae8001055a1da42c242ada9d206ec1d6800126a2469c156967d2a0e37f4b188493215e2262156c6ad03760eac1d6800126a2135cb598f4f044e3ff42d141bb855a4464a889115037601cc03a83b905264e44a908550855b0004b598013072a5d4c2c287ef03760db4556837f055a5e2c39884eb223620043c34735a6a61262156c58500261d74000859f0b422b44275842f014a1cd4bea966f055a5924247811308be26d428b4735a62a18aa1bfc3b914d2004c000859f0b4213ac56880a510d6228c1339711221e1a8c39a860b06460dfa568c00101362bc2556c0012d66004c1ca97530b0a1fbc0dd84590896275424185a114d347dc31549f3998242cc4cacaf915f6643c57e492b8a2a055c1dc9391052506ee009836f072a1d74000892b2a42043488a95110c325f540c880972cba19ec2c281bb15d60ee4a82990892570004009836f072a1d74784964f132921265b78fb08913656424488491e090c3e187901483373f7c797819b1f5113de1e5805309ee0ae2187c34b0e660c3a41ec1711079246622d84dc9133517c36347f582e251e425a941d19091dae01182268b4749d43fa45298c0a18aa27bc52f09ed10d63de8c48885714c449140578a3a168a009c0010326004c02b83af075210dc0098057075200041d780f7086a1d6c8fb842b221202bc01196970a525b049578f5d0dae4402294c0af265600040c987e90a5234f43b4d64f1e1114a600081931c5e585c2c2442baa424b74013810f085510d600980f700ae0ea400083af03261684884932b015e008c00c802125ba38bc23284350eb24abc36d8b3d248e1aac7ae44358002064c58740578ed214a40008013075a469c9a8843500ae064c5c990ff0c691da6294801301f63d3c00093512a760004294801301f63d3c1d69351086a015c0c985a122124cac05782d300460234355969712561d6495786810db6197a2b4c0a5101d14a621a80010326448c1da801301ee2b4221ac013000210d4279c0fb1a7510d6a909015076a10d40008193314a00042cf85a109d654841da839b0a520dfc02b87690ed614345974435968a0e6a15bc8991c8e06ac0cf8e3a80af004c00082cf05a2015c15b8435075a3d3c58484f30cf63c24ba684c12e96450c2b4859f229647dc0fa4569935213ec1bf44358002064c02b9123056f000430c801305a24424057867b056e0eb421a8759155a1dba21ac3ad0fd2378c1d682d1221202bc33d8de12b710ade16880af0cf644240008619076a0e6c3ac8fd92b71015e00982cd059e0004a908057073653a44a285a109d6248c294837e83eb5d2c21790c71db5048e0fa858480af000400982d11a7618642b49109015e2d14010867b07361fa409a80751bc6367cadc40138002064c091843500260adc02b8013086a048c0008193110a2e14be44337a1fe21aa02bc013086a048c000819322462464be44013886a048c000952125ba00a4013801b004213bc08780130756015c03789450e7210ac19b85a107361d643878529294229a4a894057886a4b7408780272a42000402b842b8696251439c830fa1b20cda02bc43525ba13bca9080010b3e015c29480872c6d015e1cd801380ae10d496e810f003605e4a90800113e64d448d397c9128a1ce419b8013061e1d64215949e861f4b74013830f0fde21aa4f9c1230ad300040c984378ad22efa02bc435024600040c980570c322e0c21b46198d361a742d04437a5ba006c0bc839b12c600e202bd2dd0036000421b806f00ae53a42d084d713e63c342c289fe886f4b7400d81792a420004be489ff0a06143c286876f0b0a07d461e84d10b3a16841f287310c3110d65a78b61305a) (q (ReplayFast.packedGroup 6 0x18942cd80bf3211048e009808d013a015c049839906f627b475485a12c9e048cc52427b80261c5c2838aad225a4324c62859a824727b4a3b85a1017e370445299090a0e4324c62409d80ae004c1cc809d2dfa2202065c6bb0d81027600989f30119025e24284dc80af004c4d581d71d5226ac046801307260c44182830b01260e6402b81d724460ee47eb81d700261c5c04b84fd0dea434c04e852906590276268867b0675025e1dc8fd70026025c2348507321261dc1504097821a02740cb80970c825ecc33f9694813b19ec0cb97b30d7a5bc202bc9ab03ae06cc04680130726484c188830b07320bacb6c85851d16415c7bb8ff71dc2406402b809d02ba562440287c728a62064239851d0b350236049801307260e64065827b02461d6c2cb8353058e1a6c57e83a9254e008c0468eed28de1aa416c891a858f1614057968f058d0d4e2cb875b00261c5cb6c92a32dea2a343c1946f058d048e13d80cb28ee024c009871705d6048ccb18afd075259c4b7e92a703ba119423084b70c4a0d4c29e860907b240d422885331d62037c420824d2cda3ef2228cd0924724b94bb6859a86a7004c38b947708c212dc228947703ba658c009871706a648e4c0a859a896f5d6493c43538b365d04a7c42c78dda1892091c0cb02463bb213dc0cb002609ec3ad8353058e5bf407b86910d361aa416982d9289d0b1e0098353019609ec3ad8093058e1a6ca37846508c21a841dc83090e2a18aa1a9ceed04f6032c009839325f2044c75442c784f6032c00980af00da597c754427b80260e4c0c983d911c9032e009839307320b1cba980cb04f60c241d4835106a6448c8fb858521a6165c312859903b2614c25b93913012392c81585fa84f7004c1cc9753058e032c2c280930cde3aa413d81db28ad19be06582c715f2004a065c013068e004c16380cb2ea60e64891858503ae19bc1dc491b8636513caa8956b05a519be16c832d2c5e0c6c89486e50e6e476c23140cbaea60b1c00983930732032c1d4835106a6448c25bc58503b224e2065c0cb22450886009964f15f5032eba982c700260e4c1cc87170b0a07640eb8afd059e0b4411080cb0b361a7421791cb0932060c88740cb83ae2b8c49b80cb2005119e39b972d063509ee16c803b26064eccc8d831a83df1ce42cf40938126194c32d864b096e2bf2091c013068e3f5a049c4670cb6004c1c983990e2e263457e83a904f6448c182831109fa140c37a8093002613f432d864b0e2e3acc28685ef0c55024e00984fd042a5f1c17581232afa07740b785430a1a46543128409123614f43378ffb012656440b4816d1fe5024e0f7809296070b449a4427b8ca6196c325965d03ae09ea57ed87b00252beec3b859a95f3075c7544ae18a864e9a4c6c98d31492ab6896996e931b004cba983930cb6192c329908c88cf194c32d864b0026263425b846713e70c2c1dc4467931a4cac036801308ce597c0098ea908cf119c4c6932b00da194c32d864b2e764264a3b84b700260e4c38b89f3155a25dcac6865d0ca6196c32582d9284e0cac18d82b128b52ab6329865b0c965cec38b8a69ac5e1b94a7c4841a06a21242998f0510824cec7f949f380da1974329929d09325a02233c98d265601b400984672cbe004c4c68ea908cf192c329865b21321974b9d846726560174a3b95b900261c5c2d0849931ca487c889859e9357625c009498d8cb6004c4c682c713da3aa2163c01307262c5a152c253058e44e419e42158cb6095c15282151d6609124cac53120e1263632d801311cb25842cf48a391ca445a376c2b93211190607f84831b4a22e202bc05720ad1346a82844b0b0912366a58d2b034e366212fc6ed02325eca110c4c109a2114c2cd90030ace49e202bd0191eee3fdc0ae82208027097c02b86570de2004c1bc94770dc6193437885d70bb65f6cb38915f0519097e009848d216e097c1ca801289ef58d4811425f8026015c246825f01ea33ca12fc48d0026015c12f80f719e5097e27b88a300ae004c24698b50772097c8bc932b00e219024bfcb1b037e06e475244f789ee015c451848d00265a6c8bc44f789ee123485b80129147004c02b848d112513de00984f7091a4eaa34dc69b0cf6426425b86c691275d8c05647f58a5a60522a8c6e72e8513de009848d16060004009875d00ae1234a3b88930b4202fc4df84f7085e0dec2338551305e469c9a880f52bda46a46ee455180023bb4a908507321227ca27bc67b0d3a35ba246c0572c52015c009848d072a5ffa246c48d00ae3f5c8fb808900021ccc9c8834b1145123600087f50aa2015c009875d28ee0b84b6c967125465bd41db837b06de229427b939328de16842cf8ad10226046c2468739014a1532452c995198113de1bd806d00e2004c3ae8001321215ec94e84f7014a631466b8b05160e2e8457048a3914a06423fac05701120004a3b91a52165154602b800129d25b64b3889690b41015e2a886f100ae004c32b83788aa3015c00990b71146015c000855100260eac9a891a7316a1d748ef917908aa194c13c81712b1a18cc3fa863492a3143c96a48a38aa2004c02b91232a4262d43ae91df22f2192c45183b91aa61152451d8a522460d3428792d50a1a1cdcb6e862a900303ec16947f58e6e1c4c3fa4551a9d2004c02b8551216d1fde33b96dc8aa3) (ReplayFast.packedGroup 6 0x18f4135826d2c4628ac52393cd0971034e1a280d3024a175c2ea862b058e610440c4345868a04942ea85d70c560b1ca3f4353813254bc1a944f3985a286c1c28a9e86a7450c2c24345b24604941a940d3824a34e421498c704b602642eb85d5132a56fca024099813216d470940998132034c0928dd881a70264326864528ba648a04cc65701a613cc2ec83451a7202640e4827fa19e064a04cd5211a1a1b8c32a86570de202641a3827f32c20cba2ecc0d30dc61bc413f83af066113ce069857d27ad0d1606983ad04fd034e1a280d31a72548413f992b08a10d1609285d70baa18ac37186f10c8a176c8e0828c81a712f42d385cd068a34e413f992b07521e0c06999291c2e4b7c0b795990a3a15042798053006a381c6d397fb1b99034e1a28d3904fe0ea42e692df0caa195c686809901e264b40ed986101a50d162be834484ff049432685d50c8a175c13f4345824a19342ea86450bae5bf413fc6c70c5504961a29211068a017c00d812504fe0eac1aa954b119a04d43924345824a17643b4817f0e2a0d1403583b28ed31c5437885d91a22096c9354715824a05f470585d98bb21c521a2c1250f3205fc3fc842501fa1da41a293fd1a390d163b487990ff21094092817f01fa01e41d6826106891fe63cc85d9824a1d344f085d91c1e0d1628183448f3365cc092476987560492392cde11a920bd46d345d98c9a175432285d70bb11bbe3929986824b383c38a8503024a1f9443a41258e2a1bbc09287990ed2015402983cb0caa1914b38973e8f331c541a783450ddf19342ea86450bae64ac2ecc2610d8e63b2092c27f069e1c5437785d70bb21594c3584f300a6365c6ff8da71a9235dc6e682510f320492377c34f068b09fc39d86e30dde1bc436d8dc51a923734c9c834489e713cccb087f88f7f014c1e586550c8a11ac52b8fdb1a291e0e3c187bf1b1513ce022803f1a5d12f60298411082637e213fc7690e2a09fc0bf84bd253e00041aa88812422582a25ec4bd04fe1da437885d50bb6228445284f3075e0004c5b8316914b191432686c7114a0d24440c4bd0e2a1bc42ea85d71101228625e871504fe05fc3b486f111ca03ec45048e58de21c5425e88a50e9a449a452c64d0c8a1b1c13f87150ed217542eb80011149228610390dd000112f638a88a111ca09fc38a876902fe4a7c25e800091cb09fc38a83ad0c9a1bc42ea86450bae1b1c4728b8b0001239613f87150ed217542eb88a5a6a263b213fc27f0e2a22862818e0e84ff347413f8d2304fe341c38a95b70ed21594371864d0f0e167c15ad48d000109fecb18e130e2a1da4371864d056a228413f85031a4264a451f998491431c543a6927e84ff1c5415a817b08521d3402983cb0a064034ab0827f0771220618b826131d90ad638a874d0c9a1bc42ea86450bae0ad4000955f063663b4c9586c6856b1c543b486e30c9a159415a48418a4240ba40cd52125bd1e0e0b6816b1b011da62b787158dc61b6c90e46edaada228468581a51ac51b062d3858b13dd139e031805d09cd1aee009805727051a6e01295e48cdf35c46c74641a262002419687372ebd18b60c9941321ad182602b801315fa17ee1668529868e14a2299c1d91d5914a6bc880092c5e0cb439b940289a30e0c1c78ace88cb45549ee4451868e002202bc0570bae1934228846503a23d3c0b891a726a24a7c07d88992f6112f637883ab32ba0c6a163c64d0c8a0b1a25bc06300c2631a228c0570baa175c228862a88cf1c6caa344658026015c371962e88a3015c7ec83538c9a19141dc82c79b421b1a02bc01305d6015c0f7864f0cb21d6c1d683ab058e35e46f68dc71b9e49946b081d11e9e452c2d080ef01fa150424c433b96121532163c1cd164909ee16c913108ce0cb20f7c05700260eac0f782218e72509c29d913083df015c0f7801304420744754422180ae07bc8fb83ab00264d449c88ea90e6620f20f7c05703de074c2cf41ef80ae004c1cc83ad0b3e088418883ab03de0c1413d871709fa1bd4163858521a61cdc31542a1a01e5642141ce7920160a0c81b427b83a209ea110c0570b3e07e40e881ef07560eb400983990e2e0a8419d85850d6e29a40e8801305d6088477385850a7a07f40fc862d087a0d4c948968b082a1144713977688a3166ca1195cf182a5d221a9c1d10e2e114c28b86e52c5d0cee0f7859f0542015c1d6801307320b1e3b4859a8543015c0e883ab075a09ee00982eb308508867d88f7520fe414c932904083df015c0098393039a064a091c733226102feb51944709390276245869d090a592436340938a8614ec714408da0f616a483f4057811a015c04e809300260c44708850d0a060c2c05f81b30246076c0fd99631c1236646e78da91be2380429e816d1e9a094450685a9240d048e370962f002502fe009850d0266140c098875b0dc21964323830b2d0202fcb0e83b92a165e54ab184bd26c651dc52040bf88e6452c28e86eb0dc215342478d3481270274009808d0622024c05f84fd024600ec11084fd00263accb0b412380261c5c0468305017e13f437a809d0126048c8fb911b0f064d4c32f867b0cfe18aa091c08d00260c1405f84fd00261c5c0f786f4817f004c046830b0772015c05f94e9314a03dc9c89771260502fe091809d00ae004c0468305314a51dc0ee827b15c2))) (q (ReplayFast.packedGroup 6 0x2bbcabb8ab885171d8c93186f919f1032e18780cb0d2e0c3c9bf84b30a2a032e065830f2db24e5c57a84b30b9a169434e828b06de146c1dc911519c20dfc15985790462334c6658bf916b2223c43293a28a370a2cb5982cd059e0ea467084552d8a0dfe8b383a317510a2e2e685a506fe0b4416682cf219e46248878d2881970c3c9bf84b30b9a1694065828b0f3242dc1bd8af70dc2157c187937f09660a2c28ac51b216d0a2e065830f26fe12cc2e685a52d665b649cb822d15ee1b8428a837b0516157e73783b90cc20ce439288b1115e260c426969915662c049d18ac48517000c1b7837b0b9a2bdcb5984b30eba169415e82cd059e0ea422a8113248e198439288b124b60a2cb11869515710a2e5598b0115b20a2c562451595622bb456988e9157d12ce3ae85cd0b4a1454b5988350965032e9bf830f019642dc2af869796ee45e22afc5150a3717342d282d1059a0b3c1d496e92da20b848bc84551a525b148e485170dae0cba28ac0030eba17342d2869d0cee1c4ca8a85ef272e4e3462384390cbd032e3ae830f0b9a169434e937f2d6620d4b6c84b3272e1a5c1bd836f01960b348e082b314620ee43308231221a0ce488a85170dee1d4c3b188b1115e21dc426888f0af26452065c5cd0b4a1d74b5988350d2e0db41bd84730d5a169c3c180cb1cde39041dc82670cc20ce428a9115069a1f0c3f286150e6e01e428d8101011e5f5488694a10dee1d8c457884d0abe0e8cc898ba68abf38e473984130abd1f96b72828d022e586a065c00306de5acc3ae82cf0752115408981bb0195157e7388e7326ea157a3c1c00306de0dec2e685a50eba12cc5dc8753057a0b3c1d484550226491c33087631162496c5ad8ccd01822fec145c21f05151d4e73786610ec622c44c18b5b199a4e8c5fd4697876a0edc28a8ead216512ce001869d0cee183438996dd013a57949fa96d2887319741bc430f861e12cc34b843915051a5e34b84b3061d1a5e34b8439150d1a5e18784b30d2e4dfc38aca8512622a2234bc30f087212ce2c885cc88731e0c18740438df2522c457884d1162216433294e51dde4904b9797270086092c25984388893547c1c9818d15a90c3e1878cd9061e2a0c9bf830f19ae1be462c86710d06336c2e68af1013630bc1c38763115243d42248d408d0719c466b86f9256e22a48588af10e364e845d2937523c60e846679577185d0c3e9bf830f150e52b45428a550df2522c458885909162a242e6858d2e322992245c9311509083637c948b115e213445888590cca1d4c34394e51dde4904b9797270a3e1564126820c88ef1ce438e443982da1cf2187d37f0b9a0c3c62e8cdd0cce10e42c4858719c231f4bdb8909117d10e666e8af518ba173464f84770b4a3384bdb88bf24b610e4619885d16b110e657a8c5d0b9a1e643fc8bf9033610e4acc811331c246249c983b90d2e2d641bd89db2ace0af404f82f3051511de2c68c7d094a10b423b989e8873000c0cd90b30e2a2d8c249848b09de110c28b89d50e261a0a187c0030b9a4dfc332830f0b12161c2fb843903261f9440c897f2fd62d8c0fd89ed033520669ba889518611f960c987e5186a5cdc7d745f795e624c457b44398eba636c2fb92790dee1c4c5a386830336000ca4588a92162199441a84392db25ff4221916713aa1a143f291c32c460e8c48f9577174d1f9662f84a518fd17de00189ed0fc90c3e33285cd10321634187819311422bcc5698adb0df210b4252948b1fde3ebc458819d2ab50c3e8fb830f15e62b4c56d85f715dd0c3eb7487f903360b8418781131255206633288190326224434488a115e62b2c1c3962291431fe40cd48918326337c57b8c5f186a1be41c3973729163ebc7d688b3087e1f540d8811f0335206640c98db0de31a243328b4717fa588c45486f11939206640c888195ee066c57b80c12db2393473c81bf037a3884c718ae490332bdc3fcd6c50fcb42ccbf587bf821a5f523ccd3f5072618b4a8f47838b4e223405d4743800605e498587428ed345143a4c00301e2243a392d30724c62b0238ac7152faa42ca38ad12316c63702378d0b12f691bb6b7e91228dc71c6c53b46e18e361c8c57446db8db63bcc7c281c51d5d1b6e7798fdc8d8f02bc75988428337448c0cd8b6312fd195e00194d48cab1a243498a6c8c9b1b7c59a464580061d244bb40b5816a49fa2edd3b31121176625f898484331a5410c4407a41660ea1e3c407078d175e0c28e9a84271b7c10945d5833a5e622bbc0e71311045e3728116897b05b449044b9807e400225bcf2721c9113e1d6920486a7036c85e42118422261a1a2c161258d0b1e20788d085236304717421d8dc2113a092c673116d034e3848e5081330944a3640039c1e049425b800280a71dbc31540039c26034c09286e30de217542eb862b00060ebc9be832e8007034c09286450db6000c8608d9f083a1f946ec84bd0132195c37895391a720d4c1bb8fdb1bae37546b280530dda1efa029d6fd28ee10ec69696770aed000e06981250fca17546ec809900a60f2c02b83ad325654e4545800324ee160c50c8a571b3a087c1cc8a368007034c04c8125075a376402b87e50baa54e469c83a90f062a2c1bd82bd00a60d4c548866b24c622c44c1925b2d86286410e82c70522000c6ff42c78baa2a2c33581251982) (q (ReplayFast.packedGroup 6 0xca3c44fb8006507225ec00321b500ee001803a8683000c1a044af800651ba0a3c003028d0c4e00183128933000c9ed448b8006229a23cc0032225111e001865e8873000c37a44178cca60321ebc191011e272a1e4c00326410e3617094590e720ee41978331029a558a021c57d00850dfeabb8a2885c74e648f18bbb2f6e33f205cc8b110ee2c4c4474087b0ee0002021c08705c6010c1e485cd0b22064c28683cb29d22a0c2d3838d0d162954252837f1e763fbc05c8fae8793021c28584fb05c6000ca71438d8b1a29921bfc42d13c6129441b883f08f10b8e021837f25320e342e6858b15120b8c28a8a8685c70b8c543438da5320dfc02185cd150e2a241e4836b150d0dfe043804306fe000c28584fb27b62a1c544838d06d71b8c541836b1176470a1c6c6e3150a1be41b5889b11761de434a8a29059a5b2c1dc436b8f222a149ad8a5485c7122c54140438086021c27d82e300021644c5042e38086021c1b580030326142c27d850d0eb64dfc39993910dea1e1c171819b1572448c3768b633146108caf5902a86d7000c043850b09f6538c021428ba9164adc56b4121870e0e3c596409b87ae08a2021c5cd0086021c04d850d09121bb4c3d839a8137021c021850d1126448a021c003069a064c043850b09f6010c14593db106a026c2d296b3164a0e343068120869b169c2c580ba8517000cb6c850b09f6143434b822308862b44a1787190cae2bd457b828b2385010e02185cc828b000c0d9836a8087021c2bc80030086021c27d850b27b6142c27d80030366169434e875d05c2436c39b95332dd204841c691790872192c04e84988243000c34e83d70cee0f74090809d1cde18848ca82452da60d340a2832c871b20d4a58437f80060dfc0434121a85a470204dc417080618346bd4043810e010c2bc85cd071a000c2af809b0a1613ec28681b30796636c86d96d92d9e1c6439b8ce10d1233748b397fd0ef243dc45f88bd18ba334c5fc8b5910ee216442684af0dfa5cacb979727097a088c09084468d071a0c62c40438086021c2bcc1b303260e36286819a8087010c043420d872638aa021c0030b4e13ec285838d0cae010c62c8c5f18b61be4a4588a921624f6cbda8c4e8087142c27d850d0366010c3418cda8087000c2bc88a921620834bda93db21b632744d3873700863262106c5791162496c66f8003139e274c3658bfb27b6436c650873716b63354bef820c8d970e4c16d98490fe10e36286809b0cca157c3658c5f18b61a2434b9623071a2f32365c3cb013615e4458883b13c622a485881b30d2e220437897b727a51a5e1c99449088515e69dc92b7071e1be45ab455f80060dfe28584fb29a90c3eb848c32810f021ca74830e81975b641bf40878b9a032c9bf80870b0e1344543451580060e24542937513f20b348e083b70c8e5092043c0cb150e0c3c065937f010e0f261e4858f09a32a2454286f914ca63e445d8791256e2952259cb7728e50f2654486e307120f241668a850df226043b043c993f24dd454243898ce619c45094087861e032c9bf83890b1e2a243718087079214541bd86f9230a56a41da801514524b7427686950a2e1de438988bb14b24cc21e4ca8517422992043c71727ea0e4c224939521ae0edc276865d05a2145c04383c887130c3c065937f0b4a12cc1c4837b09a20ed41db82d10c2a516228aca1f071628ea268c69d219e42dc1db865d106a3ab4c98438994b22a2454296230d2a1a3c51489d9150106c65178a110702283a065c5a7019602ec2c585cc802b546400a40cb81964dfc18785cd0b0e06c428a851b156a13441c48799158d146e1c78ab08a2b2bdc57a8af317422b6a0d8c5cd250e161c0d885150abe15e438d8c7d16b231741c483830cea10b45fc8c330a3662422bcc00316d617bc1c4875d12c230222afc38f0abe1be459f8b3331f2455495b455f871e2d5a28ac51519ba1c6c62e8c7d0d2610b45ac86750c7e30cc28d8ba9059a4704780936104e60ee433b91c9064645e44da911524f1146e13593a1117e6224b8e8ccb0c1a334a28ac51517422fbc45490b121ea2cfc9cc91e321be2e2463b85791835145662d8515238219dc63d869316ae33242e892631162260cbdc93a318624d845fb45158ce231ec349842d174e2d5c135851531a21b2436590b48a2b22c445490e721621b3c9d041b18b9a06c43d08ce100061c5c27593db0a3506c6943858719be338437c8c7f18be19c42168763116222a4459898324b643d43ea8b5b0a2a2eac8e08677199a4e8c5fd93610361145613598892e3a60d21bfcb63015a02bc161802100da055a1b5cdc112ee0ee2145c8bb0f222f82065d37f061e032c0c985cd0b4a1454145837e806f0e8401b428b8b9a4fd4145836b0abe2bd22f7cc3f07062daa2afc71718ba33746198c9f16b2027c38d88170c7e437c16c811f0d2a1a3c40985171752334c42784e913750dae1b58acb1562379455c834732910dae1b58b63015e01b40ab8dc086670b64199436b8ff2448a145cce10a360a2c45888a91166496c87a87d516b606c628d8c3518be0304b9b826d03620dac862811f05aa086c1a3831a8517498c1458b530cea31a228dc38f3295145633b860d0e2639bc2f791c10c3e4f9490a851506ff1fa41cd837e8a2b04cc08b851686ff12242678bbe86df) (ReplayFast.packedGroup 6 0x47dc54094e9150617bc50b86690c8e5f0c24898cd14ca29f451485d30c82608a323c5fb0d0e285c2f787570c8e393c9d693910d4e28a45318a330dfa0b5c7c9851f1115191e2398a170cd21a1c2e985ef275a4e443218a2905824aa48a68a530d661906443978f0bed17ee02a8a848bef4aa452a45efa3ea2912282cd790fc90a563939788801b057c14a829f100a1f1c3d1800d210d134637984fd224d132e1a38640898b13141a38000824304842f744c5898a074400085fb0765131625980010d761314b6c80af00da132c337890e899712cc35d88f70b09131625986bb11ee00042c290a513fd12ce00085910d8253d41a644ab9f2a1aea23fc6730ec500de23f857f0e1e1db432190d525524acc2b085a7237e0e644f793ad006e2b4c6088b3318ae2f3462f83a110cd00de2b7857f25664aa4387876d08fe15ac32193ad095628e42a985610ade15fc95992a90e1e43543b6847f237e0e642d389ef0ad6190c9d680370956622c5588b2716ae2d4c1d096ae895721ac057403799b62bc46178c5916aa2fd401b8cc688ff15fc387876d0c864eb42b78a8515124acc2b5855315064f8453f44778dc629ec38f8aa888db1a244aa43eb8afa10bc236857d085e19ec8ea8e6f01ee589c2b88203259d06c60d88a3c87b3037c23a83ea87af02d42b080ca871b5cdc61a40cb819650ec1b5c5b301690b8e2828fb683f70b3425940cb819602d42df85b30aa607ec2be850109fe140c27a82e306d612f439b8af115e65394577436b86d61d7c0c9848907b2448c363839a85c715b42b8919508ee15c42b6919503260b8c5b88f0309a10b8e2b8856d232a19243af8b63071a066c737988f0c8e0b8c0378631076e3acc1cd42e380f20b8c30b969081970f5c05a85b303f615f428180cb261a0dae1b58a8885c7516417180cc87af02d42df85b303f615c42be850109fe13d42b6919507ae11de9cb84bd2dd20ee43fb87372b7d0f5e324857103260f5c0ab802908ee0e34737988f0c8e519c452447796c61b6a1ebc19331590e360c9918f09a10b8e8db83b883ff51dc8b341fb8ade02d20cdc6770c1a39bc30f9214832b1a340ff40c18cce19d450e40b58afe010a04ec4ab0911010e021809d0b6a50ea04ec0b5150e02742d380870175027605a8a870afa07ec0ca9299033602d402185b515ea337404e84db09b203041c6830f1f6d027662e8c7d085a1a4c27584a119b25edc45f87390139088e426847683f7010c0ca84a1016a066c94c84c908e61474a6b8af518ba3364333980d110e42c41714195a532066c05a80430b6a15f466e8c5d15ea07ec63e819509b61364a2c994921f22ea20cacaf5304a24240ca41fb8942132466c86890cce264a0cdc0b519c1030626c84db071a064a05ac043018202d20cad8ad2d8a3c0a060c4d909b65164ae440b58afa065406080430b6a02d41eb4195808616d406080b5032a066c0fd80010d06000427585b50e72151c3a3841909c24bfc07991230446064ca4c97451162272c5588aed13064e8c55f41fb8336010c2da80c109d6223439c87e50a8e2c9420c92ff03f5066e02185b5018202d427581950996535c2fb80010d06000425084c50e72066c2a387471c2a11fc49b91228bef030402185b510fd13165798ad324822bba0cac0c1008616d42508c5f19b6131466f80b5816a132c0ca44c58df2490495b8cd51162535c41d8c7f22ea2d6a060c57d01824a641ebc7151505066eb31819b0517044c1eb419b935a023c4a581908183169c05d80c1253217dc57840c18086066c06085a70176010c4ba9299099613142508af315a62bc437c86710d120a2c45888590d6a0af4a2c83b892eb010c2d380bb099613142da945912ea3854c568977906e3c0a4bac3b9139635fc04791a50659252e086930c833760942d380bb0b6a242470a98ad106e252a060c0c10335252e0ab912300424ffa484c909276e26b2484c0f3257d1c0e4d78fe48337336c62f8c7f0cca4a6466f86f92916242445840c18b4e02ec02185b509422bdc66d8c5f2532337c37c9241256e3354458925b0182064c70a98ad106e066a060d8db13b203045a38b5b0e062eaa05ad27f04ce02d20cac94b032a4ef4a90487f9c2a1f9204ec84510fd000e001809c8127000c0494221800608820f7c00303dd097e001825e83eb000c0fa422f800608ba4a8c00312a125960018f28879b000c1e6496180062752348c0030d21059e00181669273000c5eb49378006617a495c003138124860018f52923f000cca7491b80062eba487c003171d22e600188b89207000c83b430780060c1a474c0031f9d2396001928c91a3000ca1348b780065e0a459c0032f4106660018198914f000ca1748a580065752450c0031f01225600196fe9127000cbeb489180063efa447c0032e252206001913490cb000c6f9485d800641e225ac003096920fe0019216906f000c4f6481980064ce240bc00313ad204e00189768ff3000c4ba47e580062582005c00300151f56001898a8f87000c4b247998006507a3c1c0031a991d4e00189028e4b000cb2446f5800662ba378c003248d1bb600191b28dc3000cb2e46cf80065d5a365c0032c8d1a5e001964e8cbf000c7144621800656e2153c003054d173600195c28af3000ca1542ff80060bfa2afc0032c3d145600193a68a17)))) (q (q (ReplayFast.packedGroup 6 0x17e412381b302d226bc72e9283005e03843ce903f081a473a3cec1b300ee01bc12385f9207a231c4d58f91135e397494190430f3a3b142d9965320891e76070802f02d226ec3ce903e93771034453479d808a16cc26f847327da1ecc3ce8d9b137527066a88f5e935f231c03780ae9357410c4d588c7207a01bca0a89af131a3f0a4ddc40b208213fc81d49af9cba3d7c0d980e1135e148482085031e2639f4ab949af8bf23d7c0af8247036640dca3a95e70f9e000440695f29357068c4d3c5f906725e347e149958a0e3c4a4c9cec503b64112463c8c720852626006903e918f40f402285f9048e06cc4638e5d005e26247e181a31ebe057c4c9903f30f210348e6898d0f9a3e440849086932717e44c48fc303463d7c21d903d0366114c81d840b077e26347c88109210e4b443e4498d839a41124c4c8c71cba10ec81e85f9048e05a40708989207e114c4f2903a931340f402281b3081a2564a348f910f5e2624aeb843d887a3b124c4c43d2025231e21d903d0bf2116c230903f2076231c4c48fc2918f40f42fc81a31ebe057c46385ed3125262e2f69012931305a407488c7848e2792456ce5d1f8639f4c4c81ab2b7640ca2fcc34b206112b67c8843d83b24112006c00d1cba58a40068e5d095a10f40d18f5f1f2204240d9815f048e04e43e7880d067a0bac6ac443d8366068c7af8f13087a55ca006c0730b66003494f420b890a1f0a006c20b03463d7c0af824700e601dc07e81b304c23f447ff9021001a3e4408481390f9e2034afd8f130a1a410a006c1b30672068c7af81cb1d8a40dc2fc800d05d66132105c20b207517b60e99044895b01cc2d9929e841701cc2d9929f00e601dc07e8fd12042068c7af81b3041604240828f911e26072cc268ec5206e0bac006420b8366068c7af807300ee03f47e8902104c23ffc105802f02be091c02081390f9e1f243f3880d1d8257ec19e82971e260bacc2681351f22008403f903700220a7c1df8ec5118e40f20d1c5b3034640fc07e84ac887b10f4cb19042834716cc0d184ad9e9e41120d1c8ad1e26068c1d5903102ca40dc4c58f91094200c40b885b300e203bc07a81fd13123b1483e8e5d087a0714a088a05140210ec21f84b1095a40ec50384b910da1a7480785ed3051068e4c58f91206640dc1b188ad1e26068c85b8a44931722b478981710b660724cbf8e5d1f7603bc762898b20620c8c1d5910720420ac4819829f035a28a24c5c171039216cccbf8e5d1f7603bc9a880e5261257644568f13067214f40188dc7208a56dc4c590411ffe403c4aac41512a9262e1108e36931311cc80990452c3a1504c774987839e20da456cdc7328220da2f3c4271fa116ce82185e70b6641022f4c9ef01764d3c000432186420ee22f3c5e91ebe01242a985e70169209e0898089039206423d1c113271517a682185e9207e16d482245e98f46410420a88ad1d8a17a47e180592086169c05a804d207a148441395548f471e8c2819042915b011c45687a2930b577c4c0c50d207522b62f490430a0602d23d1c5e91f8603a40ae80590b4e3c4c3d18e7d0fab48840f947a38f46410482185b38b6641123d1cf130bd23f0c07480592086154c20a9477016a3b14026903d20265ea23cdc4152aa918c6186951c8157009405545eb80ee091c1ff83bd245517a682185e78b6e411227dc43b087e578c72e43218646574481b90211d8a0ac414f8a2884933d7c0eb904480b30164c0c40cf882a10342089041207a40ec247852d263101668228981208226147c880590b5240fcb3e80ce80b306cc4c0904100b214742a0903d0bce3c4c01884fb081e011419082490f3d13ee07480e101b640fc72e95411d8909260d980590a76261c6e38249206213dc807831f029a13ea124c1b31b8e204c1918717204209247ff85e929fd179e6e38836855f041c91a40598366016481f80cf090a5a149c885a480b306cc4c3815713022624012802b00b2033e76281bf206d016682084150b5203a40b990312d8a3c4c018806d00e601d41908dc7019a033c239848f207a42bc02285eb055e0cac3ea8059201e0c7c2f387a30c6101660748f1300620164916843b16c639f22f5d03d008a42bc14b9041082a01cc03a902109ee1e6c45687e70d5a3b047ff952d0c6617ac2f393bd2e6526260d9898702ae01b40249037037206fc7c88ec5011e5a1c97b98690059261e0898f91130b06e481b4981a06e06e4295cf912b6e4112190cdc702d605a40ae8163208240c47af8f132d8a0c9c19085090a5610e24bad4771d891daea3882eb0ed64422179c105066a0bccb30495585e6502a4a5c267221d152e0a687390ace152a49bc205040601e2484c67b0d3a25a431092a691ef576c2b7834f0092012c7b3418986c60622453c07d007e038401784b92bf922360df829d06a51a9635586a5227d21fe0e38d312b6506c63f481b090cf15c42b69194900b02d42e446918d225bf23fbd20b25ea46523d1d2731149010e2db85b300851e4e02492848eaf229c393872b0b3d1d1e2cb80ec8e2b1f9400946ed9d521ccc9d6979505b20d1cb6287928d8f1be438d975c88f746e48e0847b0dd91ad62cf90aa8d674e7c41b8ea88d0701547278675802650ea337c3a10702257c4e188a91176432a324d1e3199d191e1ce83a314a1190691293768bdf) (q (ReplayFast.packedGroup 6 0x41140eb8f5f001a3f0c05e80db0366579a008c0091f2200347e1904303ba40fcb318e5d00fa41040b580bd036650040f880091f2200347e1904303ba40fcb318e5d00fa00bc822903703ae3d7c820816b017a00fc00281b30b6611cc2cd9391145247dc14f968d204240f41228521041254ec53a813f2b760f9c3e48f13020a00420f8c00d076d07760068fc3208202f406d81b30b6616a420a8957019f147407640bd80123e44124800d1f86410c2d980bd2062033c82085031e2606a481990450e9a015a067c0091f2200347e19043017a40c44569663207e16cc06740bd801a3f0c0ae800105d6410c0048f9101b600fc2d980bd0a064104067903f2cc639740d590330622403cc3a8a0d1301033e0ae81b30b521054312851d247604fa05ec00105d606cc35c8f12816f147452e4009846a033c0c280b1001a3f0c6e3903703ba0a7c810832b064640c40b480b72086000405e850f09fa00241828438816f06cc0068fc301b602140c280b103c607740679037053e40840f887d70f5e02dc23987e10b6640c411e81550b361ddc1d3423d801a3f0c06d8235030a02c40ee80cf206e0a7c81081f10fb620241b19033002e403ccb2833c83e300347e181b3064640c40b481f0846b06140068fc301b606cc78998a3046a1ef43ec94b2846b3c4c00694651f85033e0068fc303663ae43d987cb019e013c7af40cf846a033c0068fc31d721ebc3eb818501b602c40d985b303c60cac191903102d251ec0f890332086015c281850f0e9d08d60068fc31d721ebc3eb818501b606cc78998a32965033e05882b1204200347e18eb90f661f8c7608fff145202f60c2800d1f860004bc9819f062240ca027c15d27e100360d981a31ebe41140e681d31f223b1481b8109009e4084158829f001a1ecc3e587e3210e55d476090311e263ffc1868051800228a2006c1b303463d7c82281d3039a3e4481b800d009e4084028904102fe3b1414f82b10a3a021400285b313fa390c05e80d731263974239925d207e40f421284e532da0fa4af6861312850146762829f0a3a058429093f1207a1f3c3e687e70f6a27f40289893046a40fc2f8968c809f013c14b804b001a14740d18f5f208a07347c8810903a63b1400281b30b6608f4067904102fe15ecaf68e5d1c861ecc3e5908720621d1417b40cf847a013c006851d03463d7c82281cd1f2204240e981b302c2148481e8243027210143e687b5019d08f60278297001a068c7af9045039a3e4408481d31d8a06cc11e904102c2148481e8419207e624caf7423da08a074c0279391001a14742d984250836525a027d045206e074c76281cd1f220014027904105aa09142f8873705ee1094210841b04790bde0bf800d0a3a068c7af81b30b66371c2bd948d05ed0b56027904102fe003428e81a31ebe41140e68f910212074c7628041036616cc6e3802b0412083c7ff8033048261ac81e82d50af6523439682f78b9a0004c0542d5810a1094210903f207658241df92ca847b40f481f903b077e0fb2027c00d0a3a068c7af8521009e40f2067cec508e611f49f69893207d013e20e8b210c0e08f2006c005208a07347c881b303463d7c084804f2082212c3e687b503a63b14006903f2c1240f4026841d26d9019e1de8882801b411481b81d31d8a019c067804b0019033e213800526d9019e822804f0b66165c2ca8067083213ac4924067a08a03f481b81d31d8a00140fc936d1d264084158829f127d013e0d18f5f208a07347c88109206e074c76281e9000a06cc2d98dc70aa605fc03380cf094203f403c8e9320420ac414f89411276013c0a085b10a5e149c3dd93b3232e096446887cf10be0ce416a8971000224b43f387ff06c650a476082f6819f06cc82281cd03a6019c00280cf009a4db2067d04503a640fcc4981a31ebe073476281b3207a24344c5840d0f1e2652033c4250842106c486400da0420ac414f893a800b00147c8898d134d00160028fc3034601cc03785f9067201dc7cd4005801a019c002805b88b6410a002c0cf1d8a036c29e85f902d200340338185068a091c2d9903f00b640fc21d82470b52410c82084612076104428180051e25016e076851d07c2410cbc9846100b6140c42b90412072156a1f0c51d01b648dc46340cfa8ee003202dc45b08c240fc437903a801b019c21d81850bf206cc72e800d1f8662640b483e0801b17b472e83450bf2091c0d98ec5019e3f0c0d18f5f02be04240068d5d00b500360d18f5f02be0364006903f0822105481d904127d211cc98c852d2089033e762853d1cba019c21d83450bf2091c039806f036616cc0b485d52a9e256423984a7207e1b4c30b913f2076104c82089e92089019e1a285f900de01dc0d985b3019e3b14033879d09be11f4822479d9f8605a40c2824700de40fc3ce80af1f863974c4c88a6918f3d7c2a0904480cf033c762853d03463d7c084806727ae3972033c5f91312036401785f903463d7c0af82470366019c3cec411082a40ec82084ff2085033e06785ed1f85033e1a285b3090240fc5b18e5d048e41140ed8f5f019e57da1a2c06f118e0d140578e5c868b411401785f9207a1e747e189ab1f22068c7af8109135e1f343da88c7048e06cc0e98ec501b256acb04834508e640fcae39040935f068c7af81b3210d1e764d5903d008a) (ReplayFast.packedGroup 6 0x9d4b72832d0ede0ea4786400389d61c3c3ac811b0c3219e4275870f0dce1dbc00191a7075a4d4401c886d241a0cea001c7590cf2000c38785930dce077416c86f50412004c0a282cd1452191c115cfdf2f823ea2104c6e703ba07c60098a0283bb13ac3ac85650a9a191438241a98e1e3d840d440c98c4203220d4c4eb0e1e1d640d49311268a53b4340867d03b906a6a4f81a90dea1594052805719ae32445528a07275228720eecd7b106e58da0d5c0ef1a7506a6387873130c61db20d1c4eb0a21046e39c8438817b2584459405b8eb219e4378405989d600ea027c565101d00fe36b8a4e80230f4409340098012017c031806100ba377a004c0111d62388402f801b003a018401f81351d22069c46680091d960bd41138eb480130024763804b1d7a012474e83a91da615dc002403f80120d1c76340119c420024763804b0036004474892dd061a0c2c75a8ecb05120ebc00282b120562412008c0091d8e012c1d583af1d96001415881ad20562322004c04906724a5a002c0091f86068c7af800d000a3e440e19036800b411482180091f86068c7af800d000a59f4008400580123f0c0d18f5f009e3c4c0ad80050b66064c01f903d207e103402c80ef28ee58c46fe97c91cba124c9b08273206261e415982f32a3a3ffa02cc0091f86068c7af80110019013e01f903d00123f0c0d18f5f04661efc2868503207e40ec820901309f625ca01fc00d00123f0c0d18f5f2a0e004676281c7206d00360048fc303463d7c006904102c2010400285b300223c4c0bb982f1a764a7c72e80d701de40fc0178ec5082a00fc81983ab2062013cc2681351f2200a408197f9210e11cc80987cd2cfe13dc6ae404f85d60c44150403f8b6600140048fc300223c4cc178e5d06f600fc0d28f9132fa613201fc5b3000a00247e180111e2660bc72e8d3b01de3b1403e800d208205dc94f903f082a00bc0d18f5f02c228144fb84b92086013c18684f7041e00fc3d8921b1309013e0048fc30b6600140bb9351268100460048fc30b660014006904103463d7c0089033009e39740d68a0513ee016417582f120625f2488380d701de3b1403e887f2a3a408202cc11f13f62644a6f85571411013e0089033000a00247e185b303463d7c4d99031020a421c21a87c8802300247e181a31ebe041401880050b664d441d59031210e4ecc3e787c90f9a20343de95fb1ffe0044036876b006200140048fc30b660eac0d193b31ebe041481890870f9a1f3c40695fb1ffe00448d393511b8e3974027903f00b202f4762405980123f0c0d18f5f020a40c481b90870f9a1ed408f85b300fa036443f95d71c8640842398297041e4ec49f2860d04f608b2027c00500123f0c1d581a320623d7c0829037210e1f3c40695fb1ffe1f343da87c90f7a2084006904100620584020841501ca473427b820f007e3b14a0c8f911bfa0a5c1d2835f032500fe03e95af1c8640f414b8b2080231ed400280091f8616cc8d3935103463d7c006904102c2010494f82072b3e40fc06b80ef1cba105476291cd00fa56bc72184f7207a0a5c1078b20801b00247e181a31ebe00142d9817f20860034818929f040e40fc07780f51d8a39742818f13020a421c3e687b52bae06a4822400d8b6600140048fc32086140c789817f03463d7c8d389b30756397481981ad069e4ba2004d043001a3d7c01f80092081003601f9041009e14aa004c5031e26002472e80e1001a01640084009a8ee410c762804f1f2200fc82081e9000a371cb31903f208a4e4c08d811900120eec0d4805b0e8a1d2c21c41a9800a16cc2399655202500260278f91000a598c81f85b300b2003450290452726046c004805b08e612a47848a0680b7013c7c89663207e00fc82085b300b2411427f903b082256dc7af85031e26036cc15851d0a5a1e3c81e400d809e3e4401f90412086140c73e800d2089013e02d80e101b6013a02dd043007e4104281805a817b082c822405b9e26016489d404f92ea397201fc03f00b20014501403fa08a154c0f480050b6600fc72e9899115a06ac81980572c82002201fd043208a16cc0068f912f26067c819805732c640fc27e8dc7000a20dc7af94771d8a411402c85b30b52105411596830a3a167c2ce872708e6197c147843b099d003600285b3272635f408d8f13035240cc02b80098e121d5a002c0091d8a12b40048ec5017a40fc0068fc300b63974070804f24360014820803f1ebe05740d985b302120674489843b090240f4067cd4f2b2d02f602d804f24360014820803f1ebe0024762800d1f8606cc05e8f9113a208ac28e8521208a55e481e405b800a41040068fc300b640fc2d480ce80b70024762805b0a3a0014820803f1ebe4114290903d2af240ec027881d0b661204b0180678876019a067c5b3019e016e0048ec516c60014820800d1f8600fc7af81b3017a3e44115805b207d02f6004843c809f1f240068fc3007e3d7c0048ec50366013c2564005a086140c0048ec5001a41140ec98a3001a3f0c0048ec5000a40fc82281d91f2203a401f89c0800b00347e1803f1ebe00247628005036635b40bd8f132aea1f1c3eb928928ee397201fc0091325004691094b2801300fc00880bd00123e4400681dd06423d7a0eed0430022140c78980bd027f06ccab94011802200fe28e80091f22))) (q (ReplayFast.packedGroup 6 0xfcc1cb95a480930b5400488d50096012405d88f08093235416a800900960f8402382350092017c02e88ed0402079202fc8d50012011c0268003046a125c17288ea80bb0a5416a988711aa002402583e1046a000c026804700be23d41f48edf212212942be88e68097012c02e805f85ca235202ec29505aa012c40785a7000608d402f805d040e305a025c29505aa002446a805f00ba0184031804b0002238447688ff12021c04aa6404b808e01340018235092e0a8417b804a854308d4001804d008e63f214ac047009a000c11a8497018e0a8211ac8d5046a0f440004235846a0b542cf88d5046a002416a83e1310e23d414a82ef11d50a5646a82d5046a000c182804d008e26e4a67829500ad0c1600488d505aa08d41f0831b310e23d417788eb0d4e0c12177c00905aa23b406388f900060134177431b85aa08d42cf4305860a08d416a800306361612182c9bf046b235411a81978002065c9a786c0846b495c46a82350002065c9b986c085ab0b5411a42e5868a000216ac08711a90a86c7e899884131d743f2404b818e006c00c801d003e267c4cb89a51262266a001c0c700be0174030806304120a842728003040e0b94a8182d52005000e02580c70542082402e806309ca006c00c83050b2a064400143058096031c15084e70d02082438780092dde1e4c47c80a529990a86104804b05420c141a485bf0f250c16104804b018e0174026804900c616e42c389b525821382150c2090b7a17143c94209801223c402580c711aa000415084e72956012c0638208854300042d3934f13dd012e0258235801223c2025c04b11aa065c10096ee832f16441a6404b818e27144e688d5046a065c025838f1215065e46a8387009708d40258665003600640cb805d00c6031c27284a100122354a8197c70b2a07a42d783e08097031c02e806309ca08d415084a10012235402f804b008e018447f890111c61994344838711a64fbc8c388de85430024a9388f0846b031c02e806309ca128400488d505420ccca9388f911fe237c11a88dc8543017403180c709ca1284150837b018e002446a805f00ba011c03080630726000447c88ff12022374344823527de237c15e81448543031c02e806309ca0b5446a82a101390b5646a805f00ba0134023820700024c949e8951e8543031c02f805d009a006c0238061026a4c949b0951f05a659ac11983b6813b027471842098b06139a004c05f00ba06cc004820705a9077e001859e80130b5410481b30032006c0c88008831f071c7a440c783be4a640ef818f07da0c8406385bb0b6e0a8419e88ec8543077c0c780c7041316dc023804924e9031e0638321031e0c140ef804d008e430c19d820912660a8449d433b87da0c8402681df008e430c0c788ed11d60a861d295cd31f9031e190805d00be0fb418281df29d20134023806100c6253c4db8901018e430c4d280b306760a844f540c7a9d2063c46a8305129e077c063804b008e16dc46c83ad0ffa0e3c494432187da006c00c804700920644a1a83ed07ce1ce419043ed83be169ca7480c70ebe2354026804b0966454c05d41df831e077c1d593b283bf017c46a805d031e0c14024820700020074265418f83be235400c801b031e0644000805d00be01840319003072612acb7741df831e006400d81df03210ace7f884331e79077e2d3818f29d2031c3af88d50176006c00c9942831f23540238049031e00040ef82f7096618220c7c2b306f6063c15094e9018e017c02e8047009201840318dc1120223d447e846711b90ace85b82b2831f063c159c2b31a8a0f9e15094e9018e235402f805d00c2018c48088f511c623f434783872efe23721f0c62515d5031e06383e1072a1dbc36b86df244d0f86a7483e113e227d402380c72372253434a93b306720d1c4b386fd22b10f86063818f809621c2063c0c700aa2732063c0c7124e0c14063894d031e0f461a393b2831f235400c897b0706006c1cd8001031e23fc0c3839d1f31031e18288d500360064c208001031e53a4150891712e2235400080c71292237c4a789430e361a3c31f40c792b6272446a800100be0174030806307a2031c48043d191aa000402f805d008e01242b582070c120b0a1ddc68915790e9ebda8648874b01340248363a15263a484d4349806e17221a2c04b00921ccc594433d809a0124755433b809a011c76b43339b12207c367432185c2489a18dc04d008e1cd42ce43058096011cbc342f780960124396834906650026023804900123de40e08fb685e71c04c6742f1800a0ac4173d02b14510b9602f805d0b0e165410342d58366495c159c04700923702150c04d00961a649f3428f8ce6234c51442898d16604208cc11905ce063a13dc6f30dd611441a388b7063509d6b4481e084930b6428a423d8cfe5b9a11ac38f032908b63da89fc842f004c7db42098746420a0eec5b706d506a640a88bf0da1068e2a486dd09d65fb4988419f81de03ec266869d00de01c444c83fd2ab10516355915e8237000c38792c1000615fc387803725c21d6495988370e72068a001c1a90b06000c02a811b0bde29f45428a8315125edc45f88592952295208dc75900aa1c52046cfaf20ca0b940cf93d71fdd00e60468fde80073c2430c80030e1e1d6423c847d07ee15041fe8679090e111c0268217247a) (q (ReplayFast.packedGroup 6 0x411a088c33320d203ec18f825d1bc605dc085810d0222573c0358f651f4652848309065055214847659435205d08fe19c802100520e5ca8e42358b8641b20a7cea72831034e02b8e1480eb10bc38983df235a08fc03a86eb0a2e10a4069974b098218740a794770c2e6054884852d0d35034e11f871307be01d43758517085219fca8a86330aea0a54025974901ea03dc43a4075853608d403a806d0cfe1c4c1ef951505ce18cc1ab823f0aea034a176cbab172a2e942228ba885cf5d2c9958696853708d403a867f0e260f7ca8a90d3188e4e34a8e869724d618ca11ac23f0cfe1c4c1ef9515235a434c21782952e9251dc11a8c4707aa1fbca8e8619045e1a5c01186ab22124a9c42195812bca125c2cf8001115628a211ac3df0cfe1c4ca8a82952e9251dc11f90d3085e089411a829b00e210a420e932b08c659e417686e52f290a6e1ef867f0e26545414a9749047e46b402580a708221d3430b4295884e130c0254235a1a6089411f86090cfe1c4c1ef9515235a10bcba4947705360a549ac8235083a188c30f932b2736118c24b967905da1344002805705cd0a6e1ef867f2e9251dc869822505d608fc30487132a2a46b4217862100e21024214841d0c46187c995939b0fd6118c24b967905da36cc2688eb700ae28a400284f727d60a6a310c3df0cfe5d248698225047e1c4ca8a91ad0096029c208805d11d2185e33f974928ee10bc11e82b90fea053a11fc67f0e260f7ca8a86170c3e5d2c11f83e7229221b230bc6090a06160c33f871307be5454869843b0c2e109c261845b009a012c0ac813302de05dc3f7951d0c421d746aa839b30a606c46ed8d851b9236bc6e98d671a2e093420989588c43434c213867f0e260f7ca8a84c3009604cc0bb804d085e0f34355965b07711866217875b0d4e0f3230bc3df0c12140c869867f0e265454ba4823f26820c441868617277a210a30bd47727360eca11fc06d026608fc88446098cfe1c4c1ef9515085e11bc8e98d1301f244242138ddf004618cc2ba97330266144a04dc02b013517e60d9820a83e7156c0f9851d07c117b613280c68b5f1704584425784ae0cea195c32b0f05025e48180970b46121422c874889c71c24409927e83df1d6c0f786b3002512ee39783f2894b20cc23f42edadca0bb405d4417aea2203c25d4119894a29942f6860902322a1c3458667082e54045544417894a29942f68119150e105c5428887216263e208cd2990c12299434584a50bf204642a985650b5e138c53992a5166e22fa271c4e30d924c5a2d7c667238a2a4a08cc609151217e453284a502324a9445f8859082d046653885f90e1213ac53285ed085a199c53e81190b5e20ec85888b112791826304804f26fd18265428a65094a17e434598fe8bf32a1c2f6c5ef0b9301545428a650d16129477a85c88bab0f8c49245c9917e63e454445b9ae164e8a252c4a514c9120e3488483123116ce1c296228977164410084bb0b910056ad480148b630e8409245af8962199c34488870d5d16a62e180b48b270554c734577905a22bc47942e989de0ba421c454f865a14ae984832e8a4f09643714009801252a225ed0cf0e6e07d425e4515af4a0e8476a45118d0617ba222c4452f6913ee27a93bc89e3162c24044e78e724d1a18cc2d90e2e5b1418c88a488930d1cbca832d0e725b12037c6150d320f94037844889c36334c2e86ec899b198c38d82d91ba25eda25dc2012ea2203c05a44b988422dda256d4c523b912ae399979489170d7c0d983a1030e064c7d4431b8dfa1c6cbde42758af209d2122c6530c9603cc2454147aa1a1cb43ae814702e209140fe937f0aca1c24452424590e20d3c396840684830de41b983ad16ed051e2558871069e0ee412b950d05c21d749bf8429028e018c120860f048a62d4adb84f5215509061a783b909564dfca86875d068215940ab91a310e2095c18d98ed04820fda18dc2d1063512ae1a7872d2415110616691c12a8a3c0208cc43b096211042c298648007000c08c41dd80060772253c0030fed121e001886686d7000c1b5448180062012233c003126d0fee00183fa80b7000c02d4461800612ea021c00300850f5e00183d68337000c0cd444980061902065c003019502d600180b4802b000c00a443d8006112221ac003108d10ce0018b028843000c73b44118006271a1adc00306b51016001936c87ef000c49c43f38006246a1f2c00307c90fb6001992087cf000c9a443d180065f421abc00306ad02560018094874b000ca2c4199800606621cbc00315b90d360018ac88693000c99e434580063e0a19ec00310310cee00190ba8667000c4f043218006258a18dc003212d0c1600194fa85ef000c2a742ef800648f2172c00322050b5600192248543000c90042958006567a11ac0032bf101ae001806a83eb000c8ff40c78006474205dc00323e501e600184f080c7000c8db40618006465202fc00323010176001917a809b000c895402d800600b2025c00300f1012600190fc808f15e4316401f9d16236c770401d9eea3d5c2d48f7280371b840c84019921207d2004d5951115000e023804d000608d424b8009018e006c00c801d003e0a8447589970092011c0268003046a125c16a800911aa012c1f090a3255225f2025c8d500020124023804d000608d424b82d50b4e) (ReplayFast.packedGroup 6 0x42c837807d252a658c836407d80223d947e9815d0082283442b87dd082600d416381f320c206cc497983e807b093c1259007204e0c3411f92dc801f41bc0088f651fa6057473680e120da140c286906920be104c007929500fa3e8c21b8109036a02a405b803d019e418201ec0052d1a00f41258607204d00f6008803d1ec902de8368503001e4a54834810b20de00447b280b70a42418423e952a816f02a403e843714e102a6736807d1f463f4c0088f65036a10dc070815d016d01f68368503001e4a54286905f20d213f4736810b20de00447b28fd302ba1efc765983f00fa0444054811502c502a603e80111eca05740548163a0ba2234a959032822300447b2847d2c5a0442054c0a90b3a00ec0004115a0de41b4281850f0216378c08a906108f23db493f86ba822b00441f199190e561aea088c47308fa575c3dc9060801f41b4286905f1cda042c8378011001e10ec21f906502221efc53e983f15d6131456f83e08223042c21b8a7c801f41b473680111eca3f4c0ae800f2e623e8a007c50320d2143482f8413021641bc0088f651fa605743df8a7d307e0f8428e800f0a89042e837836b20d9003e0079554810b03a40429064820f03843048e6c810b038406d807f1cda3b2c25f8b6280ff378c07380e101b640cc7368ecb16c65574226845d054d0046008906e808b43c47d14033b2c643c2008cde3006607440b8958d0216411c0b58169002216eca4495931e4600a4081811502ca50cc830804500fe41942068107010a39b407a8f4e820f411c126825304a2025c8139033200e044482f408581ca55c203fc531068265b2008c03303a2004403f8e6d01b203940718ecb20ca40cc24285370b7a660a03fc03302c641b2008d069006607446f1807f1cda20dc0b58fa31e46041c085904702da05a40429061008a103cab8825304a2025c819900720be630c2ee8010810b05ac7d18107006603d4085904702da05a40b896010c3214f4ab88247221d01fe085904720d205b40b581691f4600cc0b881d100fe41842a086192c3a51f401481031e46505c832814f087e417c22280972ae101fe085904720d205b4207802f008a01fc8e687c102d63e8c01981d11bc6506441b8f2280ff05ac7d1807f02d2042c823803302e2094c04b9033010a01ac832416b8066044c0e889152ad1042e01981d11bc6204c36f810b02d2044cab4941306e105a601981d11bc620dc7918fa313ba43c40b1c0f51e29042e0858ecb006641741919027053e28a41d782b0821700cc0778f1520d902163d6905e80673f4c221803302c605a48349295076a63847d1905d0216095c0b9816b1d96021431f416982d2076cadb8fa308863f4c0858a0282d356dc7d18fd31d9606dcadb8fa31fa605bc836913b0a063c8a0b1c0331fa6110c6f1816920c20ed4c708fa320ba06e40df8ecb055e058c3a98f22855f1e9414f82e684af076c50141bf8836076cac280292b2505a60dc95b71f4605a479181071fa605bc221810b2af505a6adb8fa302ea00cc2218de32d8a606c0d9905d1d9605a4193892a82d302147e9904702d22abc1a9888d08ea0a7c819906504ae409a0dcc443063d042e0dc905c812f411c12884c280673f4c0b784430a3a14c42a0906920c205ac022840f00663c8c01881bf055e16ac73680970215130e2619006812f41a420780451bc6169c94a906d0c2e025c7448ecb0876114cb09905f0f522094b0646179fa641a494a90471e4605ac002861704a65424b3e87c128323e8a2d5c1bf208e00cc79180310a6241a42a09061081e01147e9816b02de110c2d585a7252a55048368ecb08b6598c7d181b72f5a3a2481945aba0d2103c7e9816b0a3a48ba157c1bf00663c8c0188fd302de052c31041bf837e055415799511f450abe2d580331e4614c4834854120c2103c28e8443055d16ae0df8531252a05cc07c8320837f05cc29890690a8241842078fd302d614740b78443037e06cc0eb81db1f464174765907d12ae22342d541bf9cda14c42218625252a19040df905c8c8305cc29890691fa605ac221967d20ba3b2c03e863f911a15e2312c4430a620c7e83680b514f906fe7e98fa30372280a085d4630f3d00ce2a1853b1fa605bc6f1803302160554409850f20d900ce6f18033200e0c1ca90416f81d2038406d90651cda5504765410ba08e05bc29890690a82418420780451fa605ac28e84430c42042c3cf929520ba3f4c0b5879f0b4e378c8e781bf084e082c765410b82de042c6f1824d04a2409c803831f102d1886823853120d21504830840f008a3f4c0b5851d088606cc4ab97ad0b574a542bcc06b2065110e7e98de3088620dca9081d703b6422c38b84370a7a3b2c83480db02d641b4286857909fa417c01a86210b56150c42b830708724734803830104a2411a221c4890886075cca84621876a378cc7084892a4241b419384fd11a1187e39d82eb0025186620a829b282e419230bcecb1fa6411c0b4800500fa223482e415982b2057c025834b208d182606d94771d9516ae836851d20d215e42ad9963252915e620a996320c913de02f97348987411c12685ab204d1116022853d2af241821abcde301ca03648328ecb0627074c10542e78646409a14dc40f082641841e0905e847f0c9418f8de30af20c4c28584ef2c310446088823f075e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4033905f01ce03a421d849d017e2074175885300261cec2ae40e981fa137c26e84c5234d039e0088f65001e3c8c082815b28d610ecbdd4097801e3c8c0088f65307e0274926407f808a004401e90691eca01fc830852108e63b2c0078f23012e1e3cc1f80fd20de01f42d3810502b60104070806720be177c418882f0f7a214409381290c3e1572070c03127821cec0704097807a41a4207906100ff11f48374045808a41ba033c41f012d011603e85a7007a41a40078f2300223d946f18045081210542aa9065016e17e4926404580fa00f4022906100ce419494a81d300fe000e0478dfd032620d400192da80ff03bc7d194771cda01fc211807f001e3c8c0088f65012e04140ad8041034255c204bc247012e05f40254067807a41a40088f650a42169c6f1967d1f46019c0e984270415019e0078f2300223d947e9809d01d1011603e803d001e3c8c0088f65008a019c0738fd3252a59f47d180e9836a4932073c07d091e169c6f180ef2c02074ca8397752b1639b49ea8fa30122039c20c820a81cf378c832906d00fe1a94223845f0bca35ea03fc0111eca003c791815b20be10fc0a74067808a123c2d3803d20d200447b2800f1e4604140ad851d2af2417c09387c10f5620ac0339065252a58040e997751cda01ecaef406781e61064b01806709bd011601e80e9008a4a5203ec03d20d2003c0088f6500fa039c837852120c201fc022947711ad01160078f232c02541c02240e9acfa00ca03fc0111d963d9403f800f01ce01f428e906f01d20f840ee89dd2c522e72074c00f002260fc718836b07c1039e03e80b7007a41a40088f65001e3c8c0ad855b019f146442840b7807a41a40088f65001e3c8c082815b082a104c14d906520be0274210813d0f921ef405b924f28e102deada94d908a62e7203ec0b700223d940078f23007a41a4290906120de147403e8fd32ae602160088f65083a2894765807f838e417203ec0111eca003c791810500fe55ea01ec0111eca003c791815b007a169c03e8fd3010a033c3ea803d00fa003c71881dd20dd033e03e8fd300ff00440748f6480fb00f42dd906e807b41bc03f803d00fa05fc0e6997f20da064c874858509fe1d44867407d80223d947e980e900fe419401e800f00fa235ca3b8ecb019e039c0c9859f0b3a1a9cbc488970e4e0ae499540e780223d940078f2300020bac35c403d80223d940078f231f4600f40738fd2807b3e8c0078f2302fe00f403e90f101ea081c9cf8000807b004401e8f6481d306f482e40e789124bca070c0312ae2473400987c12be1033e0088f65001e3c8c082815b0a3a14b409d90610f9a10341ec407f80fe00cc0088f65001e3c8c0678fd302fe03f409f8206819f01fc7d1803300223d940838d5080673e8c0078f230066277203fc425001e01fc04e817f01fa012c10380011cae0d441d940b780223d94007979f1e4501fe05b80fd00fe14740078f2300223d9458481b3249902de03f851d001e3c8c0088f65249a0044c1f967d20dd01fe007807f084a02740bf944501fa4a7c02580490002395c1d9407fa0de59f4008918d307e01f60078f23002255cc7b2400f801e01f483280351f4608cc837403580223d9401a803d8386417201ac0111eca0424007807d20ca03f401a803d084a056409c403d801e01f483280fd007a05dc0088f6520d2565c83790610b7a1064b4683e509ad00d63e7880d006a41a4007807d20ca03f40bb84250096091c0088f6502b200f4ae6873b00920d0c823403580fa419421380111eca058403f8ecb016e417c20980e1006a1f34007807d20ca03f40bb80410096033c12391cc81c301f48328235001d033e00780cf28ee39b2067c35720dd02de03e9065001e378c20f906f0b7a0c4a03fc7cd001e01f483281770af200447b287b5001e01f483280fd02ee56b42f3902680fb00f400780111eca01f47d1807f01ae03ec07780f5000a3b2c73681c11c1a41a40b08415016e11cc23a90612632417c06787c90f9a486c3da8d5d2b4e0afc4fe40cf80fa3e8c03f800f01de3b2c706906900223d940b080e0816f00448278f6480ff3834007906d016e41a420a80111eca010403f8161019e39b4a3487c700fa3e8c070c109038204e2067c07f20da41a40088f6502c201f47d181090a1a417ca3b8ecb0382355cafa407fa0da41a403e8fa3001e05dc0088f65048e143482f910f20c201fc05bd06f1d96074c68f407f8382210203ec00f00fa003c086862d309900f6007803d309a01fc086862c8153170c94f407f801e00f403ec1cd20dd00f6837800f00fa3e8c054906120da14fc29c80111eca042401e905f1c1a41a4209851d001e05dc6f1895100fe1c5c183884b08f2401c3e68301208e0cd406b910f04ca0eca054cfa3007a417c1df80111eca0424706906908261474007807f109655543e487cd103a20a444185df087611cc251906501fa5eea03fc00f00223d940d981c11a7603bc765407d8b6e41b2007c00f1c1a41a2007c00f20be00f6286906c801f154c7e9906f00fe003c0088f6502ba104c01e903301ee01f4054904702f2252c1909061252a14841df8a270a8a3e8c21d941480ff03a406d90651d96121403f40a9801e03dc6f18251049a401c813820f227a2174894403d9fa6039c03e8253007a411a03ec553001e) (q (ReplayFast.packedGroup 6 0x3bb20b9c0370b9d05ae0b5816f013e1c440008fb521d200d20b7c7110002527c1ca819282d710ec5858ff682d3169c0c988cb13de499ca9a931082cf1e242cc978882c71b6430e8147069e1cb402a810507364ef409c95fe82c32d2c844840b212903961cd80e482b30d3c082414f8f424d5a05bc0b72ed504fe59288b28207124c08140c98dc2032209ec61d033504ee27c8166827305ec495413589f22482095c1dd0b0904a6218949a8247196c12241218eba0ba208ac4eb0a9504462c88746821716fc2d441058766003c1da410381e2224a079c75b112103a62b2883e81c31c2419e40d98ae615d4025406f80aa0392029c34f0e5a129a007c00f075e014c03780d9000101be0078053075e01bc06cd43b03a2048a037c00f0bde0eb4029810301d1014e007806f01f60ebc103935102e254ea007c3ad001e01bc07d83af020a014c07099072c560cb408a8d3b14064e740799435055203640d840f3875e0eb40298105320e04540c940e180a601bc8d38105075a0ebcb1580e10ede03ca070c06f01f6014c1d78105075a34ec9ce9351022a1fa40074053820a0eb400783af057a07e402980010e2e042c196962f2982523422882310dca1cdc10a93e5059a0aa41558111024202dc0708129185a5cac8a8888b117a1df4bda86690cca2d32094c38707062d345b397b522fa5caa085c3ad075e54649b082db24060c5c40084332aa1014e08283ad075e641cb1581150216015406c812b00a50456a8c90bf08a9042e08283ad001e042c1d685290361042e08283af065a08c41d6800f059a04acbb581b11bd613cc34494c114e25ed445f8877327d04160858129039207441d683af020a1144a908098820b04a408581cf03a20eb40078105022a05c407d825d00d6443c24b98fd14de290c1c28a14822b05c403783ad01f6081c0e490b6820b042c09481c903a20ebc1d68115020a43fc90c8098825305c40379388824f0e841d18b7881333edc7a290590132406a08ac06f01f634ec1d681cf2a421c5c9c386430c961144088c3ad21fe097489482bb01b1042e0b883ad001e01bc07d82071f763d3c0008111294a5bf408541059cae0412088c0fb00de05c41038001075a0ebc9ce83ad001e03ec0378171040e00047dd951f1fb6073c7a7845105b23854085825d121e377c9eb844f024242ac21d83db0a06658c887908f255663f4ace909a82172dd47db410789d6158c1fa8e96820b43fc16e4103a29e07349e440f3875a43fc02a969281b30eb43b7880080a743fc029406f80de0eb4ad280d901d306c400740e58362004205fc6d7226d01be05f820304020eb41d782e106e601bc40097730a56641a037c3ad219e192c17083732a3202fc1018201075e0b3c03780e52ef60cba072d3090e6e5b8a06cc3af075a03640728717017e080c10080fb08a2112412e8e9327ca083c2b68737099620dcb6286eb26220fd40ee854681cf2bcc0c38c3081cb1c5c89386f31bde170428b40d981f6080c10080d901ca558c22440e581b20eb41ee8451040244a422440d9875a0ebc18a8e571d1e0f7423340bf84060eb41d78063059202fc07280d90a1a0f7416e40d984020eb405f96c901ca064c1d784d103ba039c06c8a030406018c2b68717059a145c2248d7f286a20dc8b296c481cf138405f40d981b20eb405f96c9059a0af4072857d002202dc07096cf0efa221c85897b725320482072c0bf0406018c2b68717040203ec70885ed00d64fd45c3803f0b8e157cb1740e1aaca2cc41c38b6c81b30eb4ad240bf875a569405f40cfac7e590a05fc3ad017e42fc0d840bf875a004205bc0b7070e0e0c5b440b796560e3c61d40ab8afa0f7c961867f2a2a0b9204ec71b073e2e5c9e7400da8ee003204bc3c1015502161878af480ff15840d1400d801a3ed203ed805185d00360069080806b2c9c0c38ab0801b612cc528e111d16069401a800d05d60c2c4c383ad308500360d28035005e05dc07780012a4204d469d8f770042040c1d683ab0082070c066800d20ae094c071815f210e1f348e684091dd6119a033c72b24f901162148fd0806744bca5f40118022003c0838fd2801f004401e800f1bc600cc76580df01b203748328e6d206641bc2de804512f2144a022c6910d7a120a019d477002239b407290651bc641bc0e984850b7a469c3e1401180fa169c0088f65001e3c8c082815b0066049c09482eb000241bc00980450a3a0be2019c0111eca003c791803d20d200cc3dd87c7008a1484830851d00fa41bc94a80852ae901160088f65001e3c8ca2a80111eca003c791815b020a00f4834807d0b4e00cc832841520de049c09482eb00261cec067855c806741bc02280111eca003c7918033307e0274ab9403380fa169c03f806720c2106401e906900223d940078f23020a056c0208de301fa135c26f843b006614742aa931907fe5a34890905f077a1a642f583cf0096208c0be87c502520bac1e6924e8067019c830841900fe01f42d380fd09be10ec0228ecb007a00447b2800f1e4604140ad8033249a049c0e087c11f461eacb0989471cd900ce03e85a700ce418426b80fd007a41a40088f65001e3c8c082815b008202dc01980e1039a5f2482382530d8a40ca033c07f008a01f42d3803d20d200447b2800f1e4604140ad8041081e148483780e1012e) (ReplayFast.packedGroup 6 0x5962f38db881330594a90800105220eac0e481d12a3a02620b2c1d11c2a0a441d581c903a209dc0e7800f03660bac0028ee3053a0ca482c8ee31f6e03744fe87b31012445c0b6816521520cac7a2429583160a5496142918646041213fc72d080e50f213bc1d12105097601095e084af015c0fe915b2bc2008c1f398b684a3003c002424b8aae61c2124c79903c9091e80f8ebb05323b0a122c65d04f209dc1a4412da8ee3702087c10f075653ac1a38a350dfa0ce49fc810f068e0eac00890e9019d043e096800f000a0d2c1bd8347146a06c412290cf216e043c85f8c471bfa28a4a7e829d05ea3ad2097c12f068e28d41d582452b4a0392122c01106960d1c867810f188e08fe79782f5201504be1a3820114060eac008812f217e43a4ae2814e825f00441a3812e845725fc1154237906e3bb20f1c19301ce3eda0c1c4eb0931000e0be80028287015c50140a9800228d2037c73927c60cc2001c13f2c52000c000800f097204fc1d5827e80070d3c09f984d0756000c00981dd1739000e09f8001032601bc001813f309a0eac87490cf2cd600440008143173a02a4c7e406f92960eac0c1806f00220cdc0d841838756060c867864b0022533c9a641838756060c4a580fd040a000c1a791d7219e197424d8011066e127cc7d81428307252c102834f0025000e09f80010756000a09fc3ab00220eac85b813f29d606c209fc3ab216e06c487f834f000221acad28206825f56940d8412d87560042087d11525ba043c1b940bd8222064a048c1e30db62baa02dc053001e016c04884870d75016e02d82cf05a2014c00780910d7612cc2e786c309a61364b4786bd05aa02f41e883b5059e003c02980910d76016c2e782d509661b0c269968f0d7a02f4097812d072604fcc5240bd801e0a4469b83a9164a060c08981bb017904be007805301221aec02d85cf09b20b441e883b5059e003c02980910d76016c2e782d5025e15ac25986bd09a65a3c361839b0eba006cc524233b0ee27ba048d0ab00b7024402d800f00a608cc98642358ace158c0304091801e014c11996711e06016e0078503016a016c0488aeb010e0f82048c00f00a608cc2818c17059a596a02dc1b300b60b34b37800f00a608cc4e5405b801e014c11986db046a06cc007805304660b3416880cd228a008c010809100b616143d38696846b003c24380b48467077435d421580a60ee2109c1cd2155083e2dd90aa809323dc10584db09b20122105c0b50b9d07060aa94c10001038e07580e31d0506fe2bf816a837b032c2e5418b87be19fc961846f084e51420b7ca4d070a2a9a09ac16525a5006600c8a87026a17bc544404faa3a05ba00cc13515121d6c50b801914e213ac398804f1162260c1248a35274606fc53f404fa1a2092451a4019831600640e08a288033285c00c8a83009e2a1409a8a8916a20e141c581bd1489070609a93911511062e00c8a83009e2a1437c81351512285c34686870d1628a45408a652572163453e91dd11361e44868847f146a0e1425d8a44826b00645418a17009e2a14344866925522a1c09a86f90d121c6c334877929de22fc1c58859146a4d847c98a28826b2a1c0e08a16809f00645418a17009e2a2409a81b503164e040edd7b514e1013e9548a8700322a0c50b81b90e4e013c866804f0e4e1d6c882936706ba28a451a85cd0716144cb7c83df14fd04d65328135253229f209ad2a9150e1c2433481db14fe63d41058a81070a0e2c3948a45146a1c2c09a963884170154543989b24c5076e30798271501062e53f8a1700aa2a1c37f8689117e22ec3c88dc324c500660dc818b2e9a006454481db150a1b6448440198032062a0edc18b0372368c1f181db07fa2a048f1917d10a9076e0c583eb0eee06e468983d32db6285c2cf81db06f65e6c54383850716291451a95a90879076e0c584c1037210bc9618a7f0df6344c1e581db30824fcc54341db831613040dc842f258629fc68983cb142e28d495485e30aee2a1a0c5c1b9031608dc543418b942e19cc53294e915121a4c0dc818b146a0e2c86888a921624a9453881db03e7588c54241db89d61c2448e872b24fe1b643a1418ba9d2299433d81b903162a1494c83550c2649fc54083c714e2166c8de418b94ca53a45448693142e19cc33d81b903b6588c1bd8385148a54643ae8717216e636c25e91d703161b841e3834483b719cc5448209038316cc52241b983722a24a7481c080331d6ca93849123ee00620e0ca170b062a1c2be8a7d03822a1437c936b115e213445888590ce606e45448a8323ba29c4c11849114c907060dc8a890afa058c9bf834f150615a408241bf8e260f7c869821312dd06f6bbc8a34837306f438481bf0372291450b83c90cae29c40fa87230382227c99a869315065d0453241c186f603820dec1bf0372285c0e08a29148a2a14170871b0df24dac45788a9109a42c4b6681bc83831a5454286f91f724ca20dfc583150d06e62c18a870372285c5328385051e4f7445490b112be280c29281bda3c62a020dcc693142e0e142d8828f113e280c390872315020fec53841b58c1e01d20d2c2ef0871006633d80188347297c08c8aa280f301e42a6419b840608141f3416fad6e182a0b5c43b0e2205ac0f4819b02dd0686c8485cf15d505be0b581e902de62920cdd6d9168a))) (q (ReplayFast.packedGroup 6 0x24c0b6882700162e720b6c1df03a1024e0e8883501260224ca883ab0bb5024e0c9836d03a258c429e8b250a3a077c29d85430016024c21c8003001e02fc82b80052a3a429c07182531c4e05b439e90a083bf58c493a41d183a22284ba987bf21650746a0399512165036e2c58031032616242c38af715b6036c0a38af281b7002457a851b174100c600481d10062010c7bb81df001214740e8804300623ddc7da8109001a3b842d38ff701b655240ae95e883c714bc45b41df9f6a042428e85a70b7a16ec850879b214d07460048031008600344de40318012162c021804f0b7a003c00285310a8614ec28e85a703a2548400190a101d6429c82b800d1e86094c0b6853d00621cf20e8ce1111a1013e7088236806b1c4c0274009801200d20e4c0131cb106fe39684fb11a1069600c8a1282e7167c7fc416bad660644089898e820f041c717415182ea05aa056c75b069e02b2074d3ad0e5a00ec38584ab04aa09ea056d37f01d2601a046c0132105013e86983d5009d00de37e94bd2745002600481510afe05ca004c0ad21d2023400481a5006e2c9c2458ab0806f0024056808d006e054495981bf0392074455f826915d90746959848b185609a45e041c9839215ac57841c9811a049c1d08c2f0cf247020dfd4b7001e0a0c9eb8581210106961cc818e82d71cb44524151821602b4959871121d200240b592a918ae2f345698b3302a23042056d0e90b4e02b4119800880571074303825b2cfe226401595ea833b5a34105418f868e04120b4d5d90519056e3b98ff880e74edc03993b4822f175c768818f1d450376354915e819300c40ad82c48183000453e40af83021d3435b409f8d5a4c4a02ac247006b43a404f80090002064c02a80131f6e4aa401a80af1e063fe4267819d1d1902be000800f26a24f5c002915b1bce05dc9a040ad8002002204fc7590fca02343bb809f01da5a0c0c981d11f6d027e04f9821015a0d1c1cc8451308201543ac87371d661344a1c40ad806e155c0469841074e23043ca839908a252ec06080ad015e008c8b740c187324e7c1a3845100121c4428185ad03d20adcc2995510761027e01b808d0eb21f941cc984121fe326c2668c96801317dc38790e90182027cc208a350d5a00dc0468a7d0012291450b8e99140618340648a8114ca174c34797d923c5030604f8a7d011a291454186670962030450183a11575030601b808d013e2a0c21d80770eb20304019873902aa165413a80dc818329f41258a70813f4acc004c037011a1c6c00490e9013e0304c208679146a3d843b7810b06f64704514811710f6292208bc71b14ca19b434a8755085a045c43d8a10822f174413585b8818302343bb85c9006e19545368a971496030450e842d022d027e0048a65011a00dc004877714fa1a4cc7c8e05117e154c2ab884514e2534c27585d4801305a404f839914fa023401b81a514fe199c38d8008834b6104541409fa1d229fc51a808d02d21ddc0d281b30326027ca5b901b043e285a04fc09f0b3d06960d28a3502d2280c53e80c9806e1bf4046871b0eb22a0c522867929d60dec43d8a2901920bdc54084ad14e1069601b808d02d229f44ce8a7e82d3023401b98dd0ad628d45418a7f04d2285a08bc26d0ba21c6c3aa918a80130b6400440c98d461cdc064852510c642bc12183f9022e0692046c1c9151205a40df808d039233120e8c19303bd046e2819122811b45fc0469841000201542d3819303920e3410b409f8b2a046a046c08d03922d6a046c16902d6169c0e4843b22fe015404f81d10962078c0008399304260f404641e3871a064c7d799631c7d07460e48cda811b10ec258808d2db23a0a0e4c169039205ac2f741c98bde1a0c0e0c1dd287505a60b4851123da45320a8c18702a105a69548c5e82a30b5c9d1826d06fa5e5a083c88508b620e201bd2a9006d03760198592806f015454290e900aa00dc06e80130002078a06ec05501ba039e618838316ad00de3878055237e63742bf803725662fdc2fd800102d6041c0b480e7183231943fd821f023e3e2477c91a0820f01540b58b3881bb0e6400840a9981e29f203bca5502322a0a019c033020a021c03b80a90066004400780052ea2147404c81fd03660bc40838281038207340e495e100f605448058f5b1d6a3e340c4829d01ba08b43e941c9850a4a8471a951d0c620bac4c88e32838300141788db725420546c3b951c80ef07e40e0807703a602640fe873902a107060fe83a4820f288c0878a1e81530564019c3ab24fe02a40e981cd040207041d58099001e06cc0e4840500660014083829703a2091e0dc858483a342047da90571eee3b8408480dd0c710596840829d1dc100ce0e484050152074c2ca820103825d441d58099001e07e40fe839905e254740198107820e248a019c165253607442758563255200cc533892483a31c3430890b8839301dc05481d30382003c0fc81fd1fa20bc2054c1f901320eac0e4839901522444019951d2f390726c3b887883830eac0e0415f82be228a0b2c165056102660aa81cf001e02640e88277048e095c0e48005205a3b8c7db901b01ba356c3db895284af073c0078099056209dc0e88247145200041a382570622041212bc099039e003c15881d104ee091c5148001039250f4255820103f24e7c1cc825705d9) (q (ReplayFast.packedGroup 6 0x4d14501800b1c2220dc03f428d8016280a143c93115e509ee2c581e084eb09642f442558ce24cca126c8b51186432a10bc4c730ad084e02b80e381c629c2107c2c7002104b60d998a5009e04b20f3c0e326d229c20e0c0e314e261dc1c681930a0900b60168131072d04be082812f076d038e522829f142e0e1423281e7053e083c5228a171bca28a416680e30382002495283470c3649a45358a0307424642071ca170382079c1f584c9053e002417586ad041e1c8c5228de5070a28a41668213000a1be423f88af109a298439f85530ab2082c15293d701c5079e14f8a171506083c52287230d120e1444f41c1853e29140f381c1070a083c99a8a82841f083c54441e7838229f4107829b143a288c33297b5034a12c447741c1853e084c0e0851d041e058c23b8a7d0aae1be400c838903cd084e0b18a84841f53a41078a830a3a189a107d4e915062a1414f8665017e29f437c871f0aae07040f3d2f10ec501963808064809315bc02441db8ac213c20e0c1c105d606c20e9c87710b25cacb978231057a1e5a092c71b0cca1be409281d30ec622a4858975d11a60e845148a0311f629ac17b81da83a70d7c16e41c1838228d2092cbb10cca1a2438d86f922a22134b95972130fe2984b93824d081e074c0f386c7024a52041c080eb118a502a0f3c6f9109a5c9c19c91512e5608c4344875507420cb4501815514e2147c1b089a283a71be4426972706724544b9582310cca1c6c344875522da45c41d08361065a280c28f815514e107061bd818e82771b448f590ca81cf05bc000403180621ab45d382c10276039c2d3816915e6070400581dd000a003c14981d3216659bcbf541d3ab32013a0e0c0310276039c2d3816915e62e9c160819d800a003c1718161acde272a073c13b0062039c12a838f174e0b043568cc10022001402b8195001e25b414984a1182e02942bd40e782762e9c334816101ce06744698274833b05846184169810e17a20b0c13b174e05bc0008af3074602345d3813b02de000457983a302c23274005908282c3000457983a3058219a4391916c82772e9c3468031027605841558de5149a096423b816917ee05be1a38393020905a6155866905e505860188aa882772aa457982ab1bca5ad45fb98db149900c65d38733027600c41f980e702dd00c65fb838b006104ee8fb813b17ee2adc018c0310cea0aaa09dc733006233043ad83472c5e2344bca93e52e0a09ec41b84fd013209d40ca84a1321103f6137839f0d2a1dea05fd391006102f61c38a0280c7018c1dc4031b0ba53a40188af1006247dcc66986d017e070464d8ba5199e0fa4059943b01fa4f5409d80bc81fb03f4b94819c81fb3b647f4886925ae4c3a05fc03130da31e205ecc2f15e22e9463c839d01663b3a042cc2f05ae2fd2039c34f30b61934a7980bf04b620f2018d85d00e663344078a03017a00c424080b501fa6292018d3ab00e6003c002986d319a203c01891f7157222ac1188161010a2bbc0b28eef03ba4dbc57941619f520a7475240bd817a04ec0c940fdb19a203c0b0820b00e6003c07e416180e6633440785bd017a63348fb968d01f261b422b81610b7a07742d38a03009e42048538fb51eee3aac37440bdb19a203c03980bd0902164405a85cf14065bd4ba940bdb19a203c2408591016a01cc8fb96c51afa02f439996e914065d9c1b6828c817b633440792e3090101cec66880f30da169c0d98031287605a411590b3017a50ecc6698e10e6647dc039828682d306ccc66880f038204ec399986d006247dc3ad8193001e50d441b84b529ce1b7c01381690756072eb72832e82d3277408296f705e104ee39991f7319a5ba41708169275500c601893d5016903f620b8ab9000a03ee1608ab0812f3fdcc37908080e325b4149857b2a526422032d2b721a20692021c05714f90036006807102ee010c102857a8087140c00680f501fa141c234850901f61cb409d90171c2222dc440801100ca284c5918387042d003628380430b82171404b901708d2003c2dd800d02ee10a402582613222284a04bc00d0086080450196c50a0e17042e285bb1afa025c0e59407022d025e20d809708060ffc2ec947731ae59ec3518894839751dc24b4043801a34ec79c81d3001e010c178400d801a04141a38002801b083c1008503041e084c177820f0132154400681e729e6015a006c20f0396140c006420f8b5e083c58442ef8616000a176d84b1c2220da174d62b065a3d0428b42e7800604ba072c4290302012a004c00901c905be004816e810b002404241a38012068a0d8c00903610b7600484f2829f00240a742d980121dc205bc009016d0b260049492858f002491942c580120d3215fc0092e790aee0048c408573002491842b7801228b2157c00926990aae0048aa6854f0024661429f80122a1a14dc00914410a660048a788523002453742858012297a13bc009154509d60048cdc84d3002457a425780122aaa12ac0091a09092e0048cf4848f002464642378012340a119c00919b108b6004839a843f002458f421780122cea0efc009162107460048b5e82db002454d412b801206e409540df801216142b080b481b73b4c06f907a812700242c24045821a0642021c17f008900c695893d50b9d002e00485870086162c2d38031164a036c0e885bd0b76) (ReplayFast.packedGroup 6 0x742040c00f075208541bd8083074206a46f48fdf209602b403582bd04da028c15381eb03da0202051c26d074206a492d97a50a2a4a2c8f88689118602ca040c85924b61d541bd833f100e486c13b86890cd2603cb708081014502ce09e860f049502b6056808307420dec1b38187049a47c436888bb0f224ee40d240ad81060e841bd8359117604ea041c0ad0166020c166805300b6005c0079397008628d45018a290d2a149c3bc88bd117621343c8806505561bf412c91dd053102ce041805b016502b6041805b045a280cc3b80e28107005c056808300ae02ce0358a88810702b404180b281831a3c54740b3802e015c5414083802e02b402b806b01060af41bd868914fa02cc0718477072628d43bc88bb0f225afc14f40b38d121654059866503e502ce15582912f6e12a445f88590c6d02b60418147045a051c00b83a9001e4da4a4693bd04fe038c0eb80f702366292048c1b50b35020e1bd826901062bc4332809131922222048c06b12d609a433294a28107020c57982690c1e0244332866b15fd0246048808315e609a415e837b015a02cc3b388b110b21df2059c147159902b61af808315e601ac00b8087045902460358af6810f4da42cf4083802e1cec0a1406b802e00ac035873b00ae280ca74802b27224ebc8a293ad001e005c035873b00ae01c40438a7c80d74e44a74802b00d6020c5798cd70ad24eb4043c0170106015c015875b001e190c32986510d4e1fe4115967100aa642407f8da51171020e01580ac80e342ccadb822a80d700ac8fb83a919822baca8787270d4e03cc03585650ad25ca46538bad19ce32041f480b31d9a051c1ce8c3680d71c9c866406380ae0aaa015d4e92ea20ea4015910512da09948fb862f0e0e4c9c97295272a52543c32187270eb6003c8ce98550126051cba980e28057005cba89527001e015c01587330106440402a807080575d441098017a87601ac00b805b1406003c1718ead1395005e035802b002e5b14031800f1c2a0244b3895a3276e42ac60b808700da4cfc9d889cb085e1164b43872481235b1400782e30181005e007806b005605cc007806300d6005c048815b01833c0c50140919e72056c8558c1732c6280c7468b5d2a4a3eda00bc3a9065a58ac00780630122005c79c8c1730b6279a048c00f02b601ac501800f2ce24c32043d30d140501ae007806b03ca0ea4855805500b64072035c02b00c6003c0438c17029201aa043c1751c2a42ac02a8001037e1ada031c02b01da003c575802f85c60a2c0ad402b801e00bc015806305c62baa031c3a900c611c2041c3930181018e007802f0056024407883a90ac6159cab182e312222baa017c3a9001e0af40178087018e029470a908301ea158c031808307265ba40ce8ac32d2e1ce409c979c81eb159c063c00f182e0454035408780b60154855402fa156021c02a402b801e00bc015828b15d500be007815b15d6021c53e402ba87605a453e4007801a00cc087800f018e05fc2b2929f040e4d440778151033e00bc128800700ae280c0959274800f36e401590831dc63de40e380068057248c01586052b4100be00685310a6a05fc019810f253e081c07780c701ea035c05282510a7a385474690592106428c84d8ee3106e00bc129840d053a04d47a24151818e043c006803326a205fc10380ef02a24a7c2b280a50aa607a466b819b034214d424b98fd1902323c123871b0df2216a0d0c0c7001a1ce40d791310459066e087800d006605fc10380ef0aca5254052837b0aa607a4298805714fa280c13b943504aa2c940958a5b03c6520c4354151af8653848fb842a827b333c8c88236801b0034071875d02a2066c384813c833700340718151013254320a8c10f1d2900360878e95001a026415a400d821e2514087895d001a1c243ae813d82a25432006c1930019049e8418ee3038e3de2006c10f02fe081c07a800d22b5043e2dd85c12155031e0638205017e0b9c1a880e481bf049c15c40c784ce10a43a680af09d6031ca1f863523ee1c4c1d58011068e000c51a84990576043c15f40c7866612e41d58347219e0022027c2e32fd60774027403782c600da03fd29915e500de57980c704d219c403f80df15b61324573871f037a2ac40cd80cb272e068455f85530ae200dc09e8aec8337066c5768a03071e0044ca68393157d06f656584c90df22ac41c28763116221dc0de80bf15ed06f66f28ab903f6110457740df95e6031c134807f01be53a457b40df95ce1be4bdf407f818e09a43388af300fe535c2c387850df213ac57b8aef0d1e1d8445888af10ee088a03fc0c7087606f4389807f0336037a0decadb0f0a031c57b869315e609a433886f915da17443b08a031162260c68d805b000a5b0c13e8ab0818f09a456980bf07d6031c5798af70e36134c37c8adb037a0f5c2e785530eea63e20dec4d3037a003cc19857d2df506f60de800f306506f656d84d30d3e1a649ea913f051a63f2063c4d30cf62bcc16e80c715b6169498c8e15037a63f43b4890727a9031e269867b12d209942be970701ee031c17785710b9d0bbe007896885bb0b742be8d1285bb2b9c57b871b09a62b6c2d292a5117a2134530855325dd0a9608282e7076d08fe11f801081870b2c061814480e71c9c1a7807307710a4e501950f03df07bc3c5407f8ac2)))) (q (q (ReplayFast.packedGroup 6 0x1d435181b50096116c250857d00aa0184010867f0e261bac447805f09a21084083405f80ae456a025d0d3044a09841ef867f00d2520c28986eb09de0174214805f258611bc07c808b01b2012c7228571223a4ec2034d0d3044a098438981310266017c055829480c300841ef80b700c2434c033c3110021018638c8233126a154c3a08f2d19ad00a62cd930c8043008439683930042183c02681b5289a1c4c09083df048a435a010c75d009a19fc03086110042180c89285ff0cbe07d42234021809a0f7c389839300ce00a4010812102624fd41cb8dcb0afa02ba033c67f21a60f7c026822500c20e4c16d875d00be09141a280bb088e0ddc35085fd0112063432f846f09ee169427e810b00aa134421087f080c30b6c869822504c20f7c3198e45084e10749fa84f7048a0d140449894809b5d1496284eb07be434c02686590eb6018405b80670316015403485652b02183c311892506221004465987700fa359a034c0b701a60042033c51d07be10ec03a83fd0be237dc1f78df080c3033c02dc22d0021013686987e504c21c4c39c84eb263610e201cc1dd2ea500961a385e9065a169c04c8032802b00e405f8055009a56a400a9519003a00e4a9380bf00b6017c01280ff288201ac37992db05a50096026805b002a00941e998452c41016e02695a9002a00e4a93801d017e137405487332a320fcc51a805b25ba0ab202dd0631e6e5b5c82682f52a624042026c0392a4e003c07185970f1a282a01cc01d00b604140308181007201344b680e104b215ea02dc10500c20604131833b0072005402d804d003a5274972801100ce141c1e9809b03460c7451a838b142d019e80b846914a9018601c801500b60134082801d001e019c53e80610415019e276801d001e169cc8490ab012a03fc2ca91110252137201cc05b009a003c00880392101016e0268105001e016c07181db00a9018607f98d28073291401c8a2880b7003c3ae801509da016c0788055016a0dac280824880b70074c69404d820a003c165804d00b6015405a856d0541016e00a95a925b65b2427692dd0dbe46a482a82a0809b00449c181b080730e7c9c182b8803b003c00e8017090e1b14105401d801e019c11a805b00c20074026964b031e0b3485b8011058e0b6411582e301be168c01c406189b2082a02dc05b00c20534033405b803a013402d800f2fd6280a00ec04d00ce063c0078069003a01840a598e72afa0dd4004401d809a0b3403382d100d206ccb25823509d614740c7805b001e1854039827b31ce55f4068837500f624946af820f10924a5401c801d031204243e887cb028101ce0aa806680d30134033800f10c10136033823509d6003c0398081009a1654876821700c1013600783b5009a003c16882cf059a019c03984eb046a02045c0806907e21a7426389b9148234a4867819880d301a41da4081859a0b44cad8533283501ce039800f076a0136026805b00ce592c1668a29031e28d411a9115002200240a795192d2e08fc1d18a03002a01541e08512809b019c11a82cf05a2003c10584d30216041420c95dd00d2013441a934a80e7019cb25823509d60b3c0078073076a020c04082d50b1616d42698179106a3fd2040c0672c96003c1da823509d6063c02d82cd146a28a488a80110012053ca8c9697047e0e8c50180810fbd020e2a483270a8d01ce0078067046a082c039818f021a4b74082407380e6019c11a84eb01061f7c2d0408380ce08d402d808180aa512a039c067046a139a033c2d1001e53a40338073012a082c08284d9074901ce02d800f016a0152033c00f076a0b3c16880e48057076496b400d8056019c05f800d069e00ce0828017077100ae01980670e4e44048fb8073028e00aa019c0bf002e0562015c0bf02b203a40158001006621d2033c0812c4a0d3c36f806681034dbc2cb875b09c501aea539528806700cc0714063910a038a029c0ef039e5d8c066404383aa1e8a00bc05307261d740218083036601ac00b800f028e015c5548a3504ae288c03286731162018c07880b30c86192c8bc8ead2cde560c55290af03a62a82031c055012d014e00b805300ae010c04181b300d60ea411680e304422c941c68d7880a7020c0d9806b002e0ea493f859e8087010c1168053010606cc0358087002d014e0218063002e015c5224043810606cc1d4800f057a0dec1c9804300b6014c1668a3514521a541d19399117e22ec92d87f30f220194155829b0e3609ac3c0928b05464d74118816d01620a44196867704561a7408981bb12c1010e1c980830366005c15e837b028e015c0218a3501020e8c51480a30d120b2414f87012c4653bc39095771539028e66b8277143a1c6c37e95770ce66004a7740818102335c13b8a1d23f64f0a040d8850d1222fc45d88590f22603c032828503724202031c01700c61cec02b8083074206cc00782bd06f606a49e18859117620440408689014608ac0c283690c761df2051cded057a233c059408186f60af400783a11fbe028c9e188bb0f2237b40d980810d9a02b41b38763030a198411580b382061da2056c277059a0ada051c3a103521fcc13790eb036e0f0a040d3c31176204438d837b04325a741b2863d04da588c13b82cd03bd018e00b80ad00c6020c1d0800f1fbe02b404080a303d60a6a051c081015a) (q (ReplayFast.packedGroup 6 0x660128018802b1ab400a4037806e006203ec4b900310126024801880f7058c00c40778482006203ac47b0031007600e801880e7226400c406d8d5a1802035d1b9003101a647b801880cf1fb400c40638d5a210a030c6ad1afd017ea74801880bb183400c405b85aa0062011c02300310146356943e809b21b400c404b8d5a18ca023c6bf003100fe34f8018807b19dc00c403b8d5a18d201ac6ad0c5500b626d80188057136400c40298df21c045fb4027a9d20052012c39305b600749019519041a0ec418b817703fa0f9c1144015a722051c05f802514520054a8f81c8802b4e440128a29002a051c05f87330f121d7402b80130e2e011a00ac0bf003200a485693610f1a0004407801501ba03140ec91b5278e015436f82c513be009a00ac0bf002e0052014c0250e660fcc0284027aa4e000403b4015802a5de40004025801a009c39980252ef202fc00c87330f12004c08c8029000a0b040d24029802e5aea013c491052e1ccc05f87870f1211843298013219e4eac00b8055005605940024025a4de059a011c01d24d1008613380e480370e141474019803613ac1198021003230bcba282090932331c5fa86f716aa0e2c701847e8033336c119801930ee2bc499b8a828033336c1198bf5070200643378af08033006445490b101fa2e941fd864880432a0c119801b09d600ec5fa8701001a335c05f873900024d7c00981ef116222bc991868510ee213438e8cce803708cc64d801b150605bc61783870042003401d80bf1d52335c2748cbf026e1c7c2ab8019115e213c291402199b6006c541823302de30bc1c38c9b00324cdc4548af1216203f401283a704862e9200dc23317ea1c040108cd700460b845aa86730716009c66d801b115242c4457884d19361c7c11983a72f025b345d24027804202fc33a8a828047008464d8c2f004602fc65f823317ea1c0466b838113420062011c23317ea30bc1c080851936008466b871f0e02336c43d969f00362e941d088a900462bc2010cbf5193608cc0068cdb0e46008461783810cde21ec00c8af1174a22a4011d0b1074e4a942928c788043336c1198bf50e0203845aa837b1506227c06080010d2a333cabb8ba4803708cc93187630036331a00cc23324c64ee4663801918b1006e9b280198052008402690d304c20f7c00c857d1b96144c2b785711c8a0b9425b4019809a008401680350ca219648698261044e008c623802907be19fc00d85130852009caf0801900025acc2ce98ea804f089c234991700320004b598d368037009c02a84af00020abc00d859d0d625ba41164035806a434c1308021044e009c011802d005201341ef867f0e26062c02a80012d66167401e8623007e51dcaf0910900da055c1618af0807f11acc8b80a0807b19fc11e8843084e65aa01ac02d009a008438983d52d6e434c1308227004e4e3401483df087608cc2f8860f007e335c2cd8e152136423c1f780350ca217f40c5843900aa13d400083632d66539c781403588760f7c01f859b0e260f54b5b909b0be2423c1f7871f1e8a434c1308c47006a087449a8dcb1d1a154c02a81ad1e5900b6217802121a6098403a86a3005900a601481b50052434c130803d0c661a8c2178021005b08cc117875d26aa016a014c04d005200848698261271a5474016803d0c6600fc2cd8e150e6e1c4c1e2843909fa062a01fc72f0d4200d201ed0d304c2008458c402da1a609840108029009a2c642be90d304c20f7c319802d007e05ec9a0402d8afa434c130822700460f7c01a84b71d7e13548844029804200a4157801880532d540108bf5046619cc01490d304c2008411380272a3a4e34307811f009a086c3898701005a00f419c880305f900f6a26804b0b36333c11987010ce64344816909b116222a42fa85f310ee42c4a77803d1969012e3ae87330f064c9a016c2330e02183c010804d005a21cc45d92dd265a00f465a91e3196100f6119803d191e1bbc644403d913a4a9467f402d8e024dea014c60f004201341199355005230b45e28c251656307c44e8701094900a6307811f00420134869821b046600a45fa8673023e434c10d870105ae5ac2014c233163a2d945a08b490e020b5c17d9209113900868698021016e019c010804b016e15f40268029036a00b2014c021009602dc2be804d005200b665f823319ae1be49e588af109a477464d4029809a183ca268029009a012c2be875b01223852014c02100c200a401e90d3044a09841ef871300ba145c09482ff10ca0364053802c80bb188c025806121a6089402e84f5014e10d201ed0d3044a0f7c33f871311ca13dc9b182df09de142c08e4029809615f402a806100420134869867f0e26112c213845b00d2645c014803d00be223c03180a10606166c48f936680bf1d6c0488d471a4a069c6c9403d8052109c025857d00d2139406b99172a56013422d8021016e015403090d30c9e017c27a88650079017e39d90d307be10ec02f93670b35017e17587f10e060acc184841316fa1dfc40582531e2100a6213804b0afa01a4c8b93b1009a116c02a802121a60894130867f0c6665b423184110dd6017c350802880bf1b8402f806280d3012c22d8427094215f402a8061004201341ef90d30cfe1c4c0da80750d4601a428b9445015e01ac246886480d7449c12f810680d3) (ReplayFast.packedGroup 6 0xcc2cf404b84e603bcb79808f234e4d443ae804b013e06443028fa6808b023c008804524d901260188080807b004c00840338d561cac00b8565028a28c4021848f00f100c69b0802d80020042012d361004e477c0088001002a003c001984d2c5200940218171261237ec0a28e37006e6444bce821e804b42fc0a3800723be4d84c26801100060004abb82e11dd60cc40128935289626a40494025a6c2004417091df00060cc485f8007309a080c10280238dca0ba200ad361217e477c00a802d0045005601280330022005439d9361004a004c8ef90bf0002003400c804902b500968ef90bf26c20044000800d003200ac0128031007a01260218fec807b00449b080010073056c006403180720042015d36100220004a3b9951005100968ef90bf26c20044000800d077200660088017075259c40129753008607744e54015a6c2004400096e9002a00b400c9697005500b69b080110002477ca888d7d021a02d40c8808f010500ae9b08011002a051c5fb90bf23be00641d496712ea60774bce4019828e4d841398011000255dc8ef801900ce018cb794019a6c20044000801523be00640149477011e0644015926d016a0ee41928501024100ae0089477007100a69b08001001a009c0a280370115006619183b8802b00549b090bf23be33040118018802b4d8485f91df0b4e0054011c017012900562d393610022005400cd0bf002e4d84008800123be009ca8699510086051401b930c802b00040068cc100264c12008c29f002200ac00c80290eee015435a4011802a008c0348a170ce600b41bd8029150a588c34780111501008e01580e3005a0e4c00a801d003200340188a29007e01d40358797007a51dc1dc8211142e0c8c002991100465faa018c0150052006401580e3005a0e4c51a801d001a1a541d183b90092285c18d8a84805b005401487770121004600c800d0056038c0148011072628d4b5a837e803300ac538802b01c6005400e8029003245dc8f192a50d0a1a5451491610f2e090c53540198056038c00a88bb0f22019451a8347003100ae0158259010e00ae01597450056082451a801500f600a40068b7b005a2a645a996b5071628a4b1195770d1e2a52016c02b041228d4ca68a168057005403d8029001a29141d08a85278622ec1ac8a168053005402f8a88803701c41054015802a006c0158029053224c464e4029853e0054bda88bb0f22006c07182c9126200a49b0802c802b006c0718015151100ae00d814701c5006e00d8089028e006e00d8015006200ac51a40318412006e14f8009148a01640e08a85024a186c00d8a16805b00c450f402b85922a2414f8a8508da285a011c1dd003e173cadb8f770ac2038c1af8ff702ba0af42d383b903ee1f643de881b28523d0c04a830d2b760bac80c801105020e4200fc1dd2cfa026c015802d0366163c01181192dea059400f4023804600b6006967d0b7a077404b402bacfa16f40ee802b012e0032015c09b0b4e04442c5809d09420284011c02b005a008a050c47705920eec544409d800a163c2de965b06b618a204dc1972cfa16f40ee96f501075d4c592800d106e42ca011c3a500450206093800c80b30164004407f832600ea014c0290ec1014e1bc864b0ca609cc4b2403b8136385441b803b00a651dc8ad405381023eda01dd083007602fc03b809b1f6e0034041805300fd020e041800c81373edc006908303863de2041ca4507425cda029d1df00a501de171800c807701dc70a8083007625da03bc0771c2a038c3f2800880ef00ec00686db0076020c70a883728ee028453e805522f2477c1f6809b024648e484f403b814e42dc053808326a2469c90683ab013a0f240c186df0e2600ec03b40a7810605c470a80090e2e029c37284eb1149029e0048717010638543cc87e50139020e04180a7001a045c08280ef2f91020e0538083001a001c08b81ab28ee456c07180551629029ec56800c81071d74006917923be192c329808312ca045a04ec033013a00cc051c171323d0276006807f2bb23eda04dc6530cba03540918494812b4454c2683b881230074097408b93623d52044c1e70011021ec3b8008810b0d1c0194083b15a0784006404d811e4b5c02680cc8103003403fd083038a3b8a01bc5a100161692012c32d055242ca006c025017e0032012caf7001a01fc012893104d1009601b800d801a009457b400d81022afc041826900be003457984ab04623bba041c08315b61a9c149408384d2017c0068af30df2522c458885901022bac332828901f62afc577861b15710206134805f001a2bcc37c8aeb01022b6c138948a81030bac00681f129b9009601298db159609a4040808315720274469808715e5020e05e8268810309a405e808100f6020ca63826927962bca041c0250c362bba040c0250c3609a433280811406524405c8aee810300941348af3031e1be438d837b0da900961348abf0e02020404282d90eca22c44c18ab127462bb4012860f0105021e332807a810b2bbc0408269157e1c0416c94c881070a1c1344081957e2bac0408adb0d2609a43808ab10ce60e2c47d96230e422bcc1b7807b09520652040c269157e280c9af88a92162020c04091e315dd020e1348abf14064d7c45490b115ce478c8bb869506dd02060a9805d828e004a012c05d15d9))) (q (q (ReplayFast.packedGroup 5 0x3cbc825907b049e255200cc1b332a21d7441b80110026459a00ac1b302262452009c015001a051c009401581ce0042009c0130036272c0d998db003200f2009c013219e192c8eb801503661d74365801b076d004e00d8019005200440a380570072004400c814700ae00a4006801b1396010c014801100320e4c00d98b522f201dc13c83f70025006e00c801b003e0eac010815931b600f2010c17d039a0044a8f813e803f006c00c810507260174008401b82de006c0018010803700540828029007600346fe8127001e0414014803b2c520db400a8dfd00324d440b895d9022644cc71b832f322200349da8153167e21f45864019802a006400f80250036080c01d96e900420db41d58031003600640128015007637f40404021801e009c0b782a4803700642408019004a00ec010801f002a014400d4021804a007c00c8015003a00ac1dc8481030200ec00682670042518402d804d135a6544080402b804a006401d800d002a080c6fe802b276e049a015c02700560e4c1738203004a006401d836d2dd2007c00a802d0063044c89981ca805b009c015839305ce0064087806e805700740138105076e0a9403e932480530e4c01640258b4e009c13a8010803f169c0138025003e004400083050bd1007e012801f0032005401498cb040a33ea014c029001a009c3ae820305ce0c1418c81268053272c0064025803e00641c983ab00220004006803b139600341d5804302b5007e082801907260044000803b001a005400d8dfd024e041400c83930022000401d80150036043c101836d2bb24c24197823b08ce13acbf1401b801a05841dc40198032169c00a802703ba4e5c0088275001a04b400f85cf003655bc2f040198022002c10085b72dd208040068011040a0054013875d05c2636c17380191bba014c011c2ed28690066aec98ab08a90056013936100620b848ef80110066006401b800b01860054101810f05ce6134aec8023066100660198031217e477c012800d26c200ac39c91ab006a00641eb8028806b00cc0a391df00561ce4018810f02d6023c03595772e8a00d2015c03323be4d84013802b0406043c10282e7309a576401181ae805700cc012803123be003406580292ce201144e540298022477c018875d005601149368837005100ce0189577217e005c019803f00f6019c11c8055234e01cc02380748067477c85f801100625ba40198017001a051c0258739014a05ac0478a31056201244e5806d1f75012e8ef90bf002e051c00880312dd200cc00680552bb2012c0934055a6c2477c85f8017012a004401896e9006600ac986403380624d840138013006e) (ReplayFast.packedGroup 3 0x34001c1b331b6000c01d801100ba000c0d9917904f20044170804f036600ec0ee80110eba014caf080228007000ca8681b331b6004c008808d000606ccc6d8027002a0b9c88a8011002607fc859401580060cb400a8019216601841dc4019803a0ee200ac013002a170c84040158366636cc269629001e000c196951d002600546fe8297047209442338f6b20160a0c797907b01d61024020824f01910056713810501b6006a001c1b331b60b8400980192c5261340b880110006153ca8e8e27002a007c02182512102386c085801a803f636ca8e8011000605c400980a3040e4a7c06b801b800e0944805907f0a7a)) (q (ReplayFast.packedGroup 2 0xc002807f036602640fc81fd065a416412d910f06c6057c7bc40098002004c1164003802e001c001937f00ad000e00d80170756003c0ee819700160034001800905d6610ca73825d05d9006e00b81cd001a00660018192802f005c0cb800d0006077409681970325005e00b887500ad005600480010027) (ReplayFast.packedGroup 1 0x4400a818f000a001c00180850001000e001800d003200ea003c005000650ec2d38169005e0032002c00907260bac00383ab001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41019 : (runProg 6 (evenMask 217) (s41019,get4 s41019 0) p41019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h91 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R Z7518 u46 46),(R u1 Z4 1)⟩,⟨(R u96 Z794 96),(R Z4740 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1814,Z5399,Z1814,Z1814⟩,⟨(R u116 Z2646 116),(R (R Z6672 u64 64) u128 128),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z181 1),Z3806,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u1 Z181 1)⟩,⟨Z1087,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1087,Z1087⟩,⟨Z2010,Z5734,Z2010,Z2010⟩,⟨(R u117 Z2787 117),(R Z6871 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z4118,Z384,Z384⟩,⟨Z1317,Z5044,Z1317,Z1317⟩,⟨(R u106 Z2174 106),Z5866,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2953 57),(R Z7078 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4482 u45 45) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z5251,Z1507,Z1507⟩,⟨Z2388,Z6306,Z2388,Z2388⟩,⟨(R Z3237 u47 47),Z7302,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R (R Z7577 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z885,(R (R Z4766 u78 78) u86 86),Z885,Z885⟩,⟨(R u68 Z1859 68),(R (R Z5551 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2705 116),(R (R Z6730 u64 64) u128 128),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z249,Z3862,(R (R (R Z7839 u46 46) u64 64) u128 128),Z249⟩,⟨Z1151,(R Z4897 u78 78),Z1151,Z1151⟩,⟨Z2030,(R (R Z5795 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z6928 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z446,(R Z4174 u86 86),Z446,Z446⟩,⟨(R u91 Z1370 91),(R Z5087 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,(R Z6014 u46 46),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7134 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z657,Z4549,Z657,Z657⟩,⟨Z1569,(R (R Z5285 u45 45) u109 109),Z1569,Z1569⟩,⟨(R Z2451 u109 109),Z6378,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3357,(R Z7359 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z958 91),(R Z4814 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1945 u46 46),Z5586,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2736 53),Z6781,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z316,Z3885,Z316,Z316⟩,⟨Z1186,Z4946,Z1186,Z1186⟩,⟨Z2059,(R (R Z5820 u45 45) u109 109),Z2059,Z2059⟩,⟨(R u116 Z2898 116),(R Z6978 u46 46),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z519 u27 27),Z4228,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1418 u27 27),(R Z5144 u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2233,Z6150,Z2233,Z2233⟩,⟨(R u116 Z3086 116),(R (R Z7167 u46 46) u47 47),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z716,(R (R Z4630 u45 45) u109 109),Z716,Z716⟩,⟨(R u65 Z1689 65),(R (R Z5332 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6474,Z2493,Z2493⟩,⟨Z3417,(R Z7431 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R (R Z7753 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4848 u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1968,Z5692,Z1968,Z1968⟩,⟨Z2753,(R Z6836 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z4060,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5008,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2079,(R (R Z5837 u45 45) u109 109),Z2079,Z2079⟩,⟨(R u121 Z2935 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4298,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1448,(R Z5177 u86 86),Z1448,Z1448⟩,⟨(R u106 Z2269 106),(R (R Z6232 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z754 u95 95),Z4674,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1761,Z5371,Z1761,Z1761⟩,⟨(R Z2582 u52 52),(R (R Z6566 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3498,Z7462,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R (R Z7536 u47 47) u95 95),(R u1 Z13 1)⟩,⟨Z811,(R Z4748 u78 78),Z811,Z811⟩,⟨Z1818,Z5415,Z1818,Z1818⟩,⟨Z2658,(R (R Z6688 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R (R Z7811 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1093,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1093,Z1093⟩,⟨Z2016,Z5743,Z2016,Z2016⟩,⟨(R u53 Z2808 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4134 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5057 u86 86),Z1325,Z1325⟩,⟨(R u106 Z2178 106),Z5966,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7092 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z620,Z4502,Z620,Z620⟩,⟨Z1517,(R (R Z5260 u45 45) u109 109),Z1517,Z1517⟩,⟨Z2433,Z6326,Z2433,Z2433⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7316 u46 46),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R Z7601 u46 46) u95 95),(R u65 Z32 65)⟩,⟨(R Z913 u86 86),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5559 u45 45) u109 109),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2710 116),Z6736,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3873,(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1161,(R Z4902 u78 78),Z1161,Z1161⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R u117 Z2847 117),(R Z6937 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4188 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1381 91),(R Z5108 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2217,(R (R Z6026 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z3027 121),(R Z7140 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z664,(R (R Z4590 u45 45) u109 109),Z664,Z664⟩,⟨(R u96 Z1643 96),(R (R Z5290 u45 45) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,(R (R Z6400 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3375,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,(R (R Z7702 u47 47) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R Z4820 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1950 u46 46),Z5659,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6789 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z323,(R Z3984 u78 78),Z323,Z323⟩,⟨(R u96 Z1213 96),Z4951,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2064,(R (R Z5825 u45 45) u109 109),Z2064,Z2064⟩,⟨(R u57 Z2914 57),(R Z6997 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4244,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1424 91),(R Z5161 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2237,(R (R Z6166 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u116 Z3093 116),(R Z7185 u47 47),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z732,(R (R Z4640 u45 45) u109 109),Z732,Z732⟩,⟨Z1706,Z5339,Z1706,Z1706⟩,⟨(R Z2503 u128 128),Z6496,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3424,(R (R Z7443 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R (R Z7762 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1023,(R Z4853 u78 78),Z1023,Z1023⟩,⟨Z1972,Z5697,Z1972,Z1972⟩,⟨(R u53 Z2757 53),(R Z6844 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4078,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z5026,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z7048,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4310,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R Z5188 u86 86),Z1471,Z1471⟩,⟨Z2273,Z6266,Z2273,Z2273⟩,⟨Z3203,(R (R Z7262 u47 47) u95 95),Z3203,Z3203⟩⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨Z1782,Z5386,Z1782,Z1782⟩,⟨(R u116 Z2601 116),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3527,(R (R Z7473 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7553 u46 46),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4754 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R (R Z5524 u45 45) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2695 116),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3832,(R Z7820 u47 47),(R u65 Z213 65)⟩,⟨Z1100,(R Z4887 u78 78),Z1100,Z1100⟩,⟨Z2022,Z5750,Z2022,Z2022⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4146 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5071 u86 86),Z1331,Z1331⟩,⟨(R u106 Z2183 106),Z5982,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2979 121),(R Z7115 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4520,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1521 u32 32),Z5266,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2437,(R Z6338 u47 47),Z2437,Z2437⟩,⟨Z3331,(R (R Z7342 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z4787 u78 78),Z917,Z917⟩,⟨(R u117 Z1903 117),(R (R Z5563 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2716 116),(R Z6745 u47 47),(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R Z1176 u95 95),(R (R (R Z4913 u45 45) u86 86) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2044,Z5807,Z2044,Z2044⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4210,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5114 u86 86),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2222,(R Z6086 u46 46),Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z7149 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4606,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5297,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6414 u95 95),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3384,(R (R Z7391 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3725,(R (R Z7722 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z4825 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,Z5673,Z1959,Z1959⟩,⟨(R u117 Z2744 117),Z6798,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,(R Z4008 u78 78),Z330,Z330⟩,⟨(R u96 Z1228 96),Z4991,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2068,(R (R Z5829 u45 45) u109 109),Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R (R Z7006 u47 47) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z532,Z4258,Z532,Z532⟩,⟨(R u96 Z1431 96),(R (R (R Z5165 u45 45) u86 86) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩,⟨⟨Z738,(R (R Z4646 u45 45) u109 109),Z738,Z738⟩,⟨(R Z1736 u42 42),Z5359,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6538,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R Z7450 u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,(R (R Z7773 u47 47) u95 95),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,Z5721,Z1976,Z1976⟩,⟨(R u53 Z2761 53),(R Z6850 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4092 u45 45) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R Z5032 u45 45) u109 109),Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7062,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4392 u45 45) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u95 95),(R (R Z5200 u45 45) u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2281 106),(R Z6280 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3207 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z779 u32 32),Z4724,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1796,(R (R Z5391 u45 45) u109 109),Z1796,Z1796⟩,⟨Z2613,(R (R Z6628 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3534,(R Z7480 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z859,(R (R Z4761 u78 78) u86 86),Z859,Z859⟩,⟨(R u68 Z1851 68),Z5529,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2700 116),Z6719,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z225,Z3858,(R (R (R Z7829 u46 46) u64 64) u128 128),Z225⟩,⟨Z1134,(R Z4891 u78 78),Z1134,Z1134⟩,⟨Z2026,(R (R Z5791 u45 45) u109 109),Z2026,Z2026⟩,⟨(R u117 Z2833 117),(R Z6913 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4162 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R (R (R Z5080 u45 45) u86 86) u109 109),Z1337,Z1337⟩,⟨(R u106 Z2187 106),(R Z5993 u95 95),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,(R Z7125 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z651 u109 109),Z4540,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1539 96),Z5280,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2447,(R (R Z6348 u64 64) u128 128),Z2447,Z2447⟩,⟨Z3351,(R Z7353 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3672,Z7662,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z948 91),(R Z4795 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1919 u109 109),Z5570,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2724 53),Z6769,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z304,Z3881,Z304,Z304⟩,⟨(R Z1180 u95 95),(R (R Z4929 u45 45) u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2055,Z5815,Z2055,Z2055⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z6967 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4219,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1394,(R Z5135 u86 86),Z1394,Z1394⟩,⟨Z2226,Z6110,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7160 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z708,(R (R Z4622 u45 45) u109 109),Z708,Z708⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5309,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2485,Z6450,Z2485,Z2485⟩,⟨Z3390,(R Z7408 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4843 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1964,(R (R Z5683 u45 45) u109 109),Z1964,Z1964⟩,⟨(R u117 Z2749 117),(R Z6825 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4026 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4999,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2073,(R (R Z5833 u45 45) u109 109),Z2073,Z2073⟩,⟨(R u121 Z2931 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R (R Z4282 u45 45) u109 109),Z546,Z546⟩,⟨Z1436,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1436,Z1436⟩,⟨Z2252,Z6190,Z2252,Z2252⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7212 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z746,Z4658,Z746,Z746⟩,⟨(R u106 Z1749 106),Z5367,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6550,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z7456 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3791,(R (R Z7784 u47 47) u95 95),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z4874 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),(R (R Z5728 u45 45) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2781 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4108,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,Z5038,Z1310,Z1310⟩,⟨(R u106 Z2166 106),Z5861,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4414,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1499 u95 95),(R (R Z5227 u45 45) u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2287,(R (R Z6292 u64 64) u128 128),Z2287,Z2287⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4734 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1803,(R (R Z5395 u45 45) u109 109),Z1803,Z1803⟩,⟨(R Z2635 u52 52),Z6654,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3550,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R Z7519 u47 47),(R u1 Z8 1)⟩,⟨(R u96 Z803 96),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1815,Z5401,Z1815,Z1815⟩,⟨(R u116 Z2647 116),(R Z6674 u46 46),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u1 Z182 1),Z3808,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u1 Z182 1)⟩,⟨Z1088,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1088,Z1088⟩,⟨Z2011,Z5736,Z2011,Z2011⟩,⟨(R Z2805 u86 86),(R (R Z6873 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,⟨Z1319,Z5050,Z1319,Z1319⟩,⟨(R u106 Z2175 106),Z5871,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2955 57),(R Z7079 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z595,Z4494,Z595,Z595⟩,⟨Z1508,Z5254,Z1508,Z1508⟩,⟨(R u106 Z2391 106),Z6310,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3254,(R Z7303 u46 46),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7587 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z888,(R (R Z4767 u78 78) u86 86),Z888,Z888⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5552,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2706 116),Z6732,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z250,Z3863,(R (R (R Z7841 u47 47) u64 64) u128 128),Z250⟩,⟨Z1153,(R Z4899 u78 78),Z1153,Z1153⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R u117 Z2844 117),(R Z6929 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z452,(R Z4178 u86 86),Z452,Z452⟩,⟨(R u91 Z1375 91),(R Z5103 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2212 u47 47),(R Z6018 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z658,Z4551,Z658,Z658⟩,⟨Z1573,(R (R Z5286 u45 45) u109 109),Z1573,Z1573⟩,⟨Z2452,Z6382,Z2452,Z2452⟩,⟨Z3359,(R (R Z7361 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z961 91),(R Z4815 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1946 u46 46),Z5654,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2737 117),Z6783,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨Z1195,Z4948,Z1195,Z1195⟩,⟨Z2060,(R (R Z5821 u45 45) u109 109),Z2060,Z2060⟩,⟨Z2901,(R Z6979 u47 47),Z2901,Z2901⟩⟩,⟨⟨Z520,Z4236,Z520,Z520⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5146 u86 86),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2234,(R Z6154 u46 46),Z2234,Z2234⟩,⟨(R u116 Z3087 116),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z717,(R (R Z4634 u45 45) u109 109),Z717,Z717⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R (R Z6489 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3418,(R (R Z7433 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R Z7755 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z4850 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,Z5694,Z1969,Z1969⟩,⟨(R u53 Z2754 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4068,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5009,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2080,Z5839,Z2080,Z2080⟩,⟨(R u121 Z2936 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4302,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,(R Z5179 u86 86),Z1450,Z1450⟩,⟨(R u106 Z2270 106),Z6234,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3180 u64 64),(R Z7253 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z755 u95 95),Z4678,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2585,(R (R Z6568 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3501,Z7463,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4749 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5416,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R (R Z6690 u46 46) u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R (R Z7812 u46 46) u47 47),(R u65 Z207 65)⟩,⟨Z1097,(R Z4883 u78 78),Z1097,Z1097⟩,⟨Z2018,Z5746,Z2018,Z2018⟩,⟨(R u53 Z2809 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4136 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R Z5061 u86 86),Z1326,Z1326⟩,⟨(R u106 Z2179 106),Z5970,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2976 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z637,Z4506,Z637,Z637⟩,⟨Z1518,Z5261,Z1518,Z1518⟩,⟨Z2434,Z6330,Z2434,Z2434⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7317 u47 47),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u65 Z33 65)⟩,⟨Z914,(R Z4777 u78 78),Z914,Z914⟩,⟨Z1871,(R (R Z5560 u45 45) u109 109),Z1871,Z1871⟩,⟨(R u116 Z2713 116),Z6738,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z277 u86 86),Z3874,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1162,(R Z4903 u78 78),Z1162,Z1162⟩,⟨Z2040,Z5801,Z2040,Z2040⟩,⟨(R u117 Z2848 117),Z6940,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z466 u42 42),Z4190,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1387 91),(R Z5111 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2219,(R (R Z6028 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z3028 121),(R (R Z7141 u46 46) u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,(R (R Z4592 u45 45) u109 109),Z666,Z666⟩,⟨(R u96 Z1644 96),(R (R Z5291 u45 45) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6402,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R Z7374 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R Z4822 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1952,Z5660,Z1952,Z1952⟩,⟨(R u117 Z2741 117),(R Z6790 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z327,(R Z3986 u78 78),Z327,Z327⟩,⟨(R u96 Z1216 96),(R (R Z4971 u45 45) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2065,(R (R Z5826 u45 45) u109 109),Z2065,Z2065⟩,⟨(R u57 Z2916 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z526,Z4246,Z526,Z526⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5162 u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2238,(R (R Z6168 u64 64) u128 128),Z2238,Z2238⟩,⟨Z3094,(R (R Z7187 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z733,(R (R Z4642 u45 45) u109 109),Z733,Z733⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z6514,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3425,Z7447,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R (R Z7763 u46 46) u47 47),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R Z4854 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z5700,Z1973,Z1973⟩,⟨(R u53 Z2758 53),(R Z6845 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4080,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,(R (R Z5029 u45 45) u109 109),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5846,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2940 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4374,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R Z5190 u86 86),Z1472,Z1472⟩,⟨Z2275,Z6270,Z2275,Z2275⟩,⟨Z3204,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z762,Z4708,Z762,Z762⟩,⟨Z1787,Z5387,Z1787,Z1787⟩,⟨(R u116 Z2602 116),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3528,Z7474,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7554 u47 47),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4756 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z5525,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2697 116),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R (R Z7822 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1101,(R Z4888 u78 78),Z1101,Z1101⟩,⟨Z2023,Z5751,Z2023,Z2023⟩,⟨(R u53 Z2820 53),Z6901,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4154 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,(R Z5074 u86 86),Z1334,Z1334⟩,⟨(R u106 Z2184 106),Z5986,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4522 u45 45) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1527 96),Z5267,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2444,(R Z6340 u47 47),Z2444,Z2444⟩,⟨Z3333,(R Z7349 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R (R Z7651 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z938 u27 27),(R Z4788 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1907 117),(R (R Z5564 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2717 116),(R (R Z6747 u64 64) u128 128),(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨Z301,Z3878,Z301,Z301⟩,⟨(R Z1177 u95 95),(R Z4918 u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2046,Z5808,Z2046,Z2046⟩,⟨(R Z2882 u52 52),(R Z6956 u47 47),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u106 Z482 106),Z4212,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1391 91),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2223,(R (R Z6098 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z705,Z4610,Z705,Z705⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5303,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2481,Z6422,Z2481,Z2481⟩,⟨Z3385,(R (R Z7392 u46 46) u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,(R (R Z7726 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u4 Z987 4),(R Z4838 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z5676,Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R Z6803 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z332,(R (R (R Z4018 u45 45) u78 78) u109 109),Z332,Z332⟩,⟨(R Z1231 u86 86),(R (R Z4994 u45 45) u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2070,(R (R Z5830 u45 45) u109 109),Z2070,Z2070⟩,⟨(R u57 Z2928 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4266,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1432 96),(R (R (R Z5166 u45 45) u86 86) u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7198 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z740,(R (R Z4647 u45 45) u109 109),Z740,Z740⟩,⟨(R u106 Z1743 106),Z5362,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6540,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R (R Z7452 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R (R Z7778 u46 46) u95 95),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R Z4869 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R (R Z5725 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2762 53),(R Z6851 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4094,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5033 u45 45) u109 109),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5857,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z7064 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4394,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u95 95),Z5201,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2282 106),(R Z6282 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3208 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z780,Z4730,Z780,Z780⟩,⟨Z1797,(R (R Z5392 u45 45) u109 109),Z1797,Z1797⟩,⟨Z2632,(R Z6642 u47 47),Z2632,Z2632⟩,⟨Z3540,(R (R Z7482 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3599,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4763 u78 78) u86 86),Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z5534 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2701 116),(R Z6722 u95 95),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z228,Z3859,(R (R (R Z7831 u47 47) u64 64) u128 128),Z228⟩,⟨Z1135,(R Z4892 u78 78),Z1135,Z1135⟩,⟨Z2027,(R (R Z5792 u45 45) u109 109),Z2027,Z2027⟩,⟨(R u117 Z2834 117),(R Z6914 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4164 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5081 u86 86),Z1338,Z1338⟩,⟨(R u106 Z2188 106),Z6002,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3000 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z653,Z4544,Z653,Z653⟩,⟨(R (R Z1551 u78 78) u86 86),Z5281,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2448 u109 109),Z6354,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3352,Z7356,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R (R Z7666 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z952 91),(R Z4796 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6774,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z306,Z3882,Z306,Z306⟩,⟨(R Z1181 u95 95),Z4933,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2056,(R (R Z5817 u45 45) u109 109),Z2056,Z2056⟩,⟨(R u116 Z2892 116),(R Z6968 u47 47),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z515,Z4220,Z515,Z515⟩,⟨Z1410,(R Z5136 u86 86),Z1410,Z1410⟩,⟨Z2228,Z6122,Z2228,Z2228⟩,⟨Z3052,(R (R Z7162 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z710,(R (R Z4624 u45 45) u109 109),Z710,Z710⟩,⟨(R (R u96 Z1658 96) u128 128),Z5310,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2487,(R Z6458 u95 95),Z2487,Z2487⟩,⟨Z3412,(R (R Z7410 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3758,(R (R Z7737 u46 46) u95 95),(R u68 Z159 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4845 u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1965,(R (R Z5684 u45 45) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2750 117),(R Z6826 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4042 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z5004 u45 45) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2076,(R (R Z5834 u45 45) u109 109),Z2076,Z2076⟩,⟨(R u121 Z2932 121),(R Z7024 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4284 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z5171 u45 45) u86 86) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2264 u42 42),(R Z6218 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7214 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z749,Z4660,Z749,Z749⟩,⟨Z1750,Z5368,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6552,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R Z7457 u46 46) u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z175,Z3801,(R (R (R Z7786 u64 64) u95 95) u128 128),Z175⟩,⟨(R Z1070 u86 86),(R Z4875 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2007,(R (R Z5729 u45 45) u109 109),Z2007,Z2007⟩,⟨(R u117 Z2782 117),(R Z6860 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4110,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,Z5040,Z1313,Z1313⟩,⟨(R u106 Z2167 106),Z5862,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2948 57),Z7072,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4416,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,Z5231,Z1500,Z1500⟩,⟨Z2293,Z6294,Z2293,Z2293⟩,⟨(R Z3233 u64 64),Z7297,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z791,(R Z4735 u78 78),Z791,Z791⟩,⟨Z1805,(R (R Z5396 u45 45) u109 109),Z1805,Z1805⟩,⟨Z2639,(R Z6662 u47 47),Z2639,Z2639⟩,⟨Z3563,(R (R Z7500 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R (R Z7521 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u96 Z804 96),(R Z4744 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1816,Z5412,Z1816,Z1816⟩,⟨(R u116 Z2648 116),(R Z6678 u47 47),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u1 Z186 1),Z3823,(R (R Z7802 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1090,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1090,Z1090⟩,⟨Z2012,Z5737,Z2012,Z2012⟩,⟨Z2806,(R Z6875 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4124 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,Z5052,Z1320,Z1320⟩,⟨(R u106 Z2176 106),Z5872,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2973 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z599,Z4498,Z599,Z599⟩,⟨Z1509,Z5256,Z1509,Z1509⟩,⟨(R (R Z2398 u78 78) u109 109),Z6312,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3258 u128 128),(R Z7304 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7593 u46 46),(R u65 Z30 65)⟩,⟨Z899,(R Z4768 u78 78),Z899,Z899⟩,⟨(R u68 Z1862 68),Z5555,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2707 116),Z6733,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z251,Z3866,(R (R Z7843 u46 46) u47 47),Z251⟩,⟨Z1156,(R Z4900 u78 78),Z1156,Z1156⟩,⟨Z2033,Z5797,Z2033,Z2033⟩,⟨(R u117 Z2845 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z461,(R Z4182 u86 86),Z461,Z461⟩,⟨(R u91 Z1376 91),(R Z5104 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2215 u47 47),(R Z6020 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7137 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z660,Z4552,Z660,Z660⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5288 u45 45) u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2453 u109 109),(R Z6390 u47 47),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3372,(R (R Z7366 u46 46) u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R (R (R Z4818 u45 45) u78 78) u109 109),Z966,Z966⟩,⟨(R Z1948 u46 46),(R (R Z5655 u45 45) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),Z6787,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z321,(R (R Z3977 u78 78) u86 86),Z321,Z321⟩,⟨(R Z1203 u32 32),Z4949,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2061,(R (R Z5822 u45 45) u109 109),Z2061,Z2061⟩,⟨(R u116 Z2904 116),(R (R Z6981 u64 64) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u91 Z522 91),Z4238,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1420 u32 32),(R (R (R Z5157 u45 45) u86 86) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2235,(R Z6158 u47 47),Z2235,Z2235⟩,⟨Z3088,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z719,(R (R Z4636 u45 45) u109 109),Z719,Z719⟩,⟨(R u65 Z1698 65),Z5336,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R (R Z6490 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3420,Z7439,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R (R Z7758 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1970,Z5695,Z1970,Z1970⟩,⟨(R u53 Z2755 53),Z6842,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4074,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5010,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2081,Z5842,Z2081,Z2081⟩,⟨(R u121 Z2937 121),Z7038,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4306,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R Z5183 u86 86),Z1469,Z1469⟩,⟨(R u106 Z2271 106),Z6254,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z756 u95 95),Z4682,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1773,(R (R Z5382 u45 45) u109 109),Z1773,Z1773⟩,⟨(R u116 Z2598 116),(R (R Z6590 u47 47) u95 95),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3503,(R Z7465 u47 47),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R (R Z7545 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z4750 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1825 4),Z5417,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2693 116),(R (R Z6692 u46 46) u47 47),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3829,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1098,(R Z4884 u78 78),Z1098,Z1098⟩,⟨Z2020,Z5748,Z2020,Z2020⟩,⟨(R u53 Z2810 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1328,Z1328⟩,⟨(R u106 Z2180 106),Z5974,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2977 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z639,Z4510,Z639,Z639⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨Z2435,(R Z6334 u46 46),Z2435,Z2435⟩,⟨(R Z3263 u95 95),(R (R Z7319 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z915 u86 86),(R Z4782 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1874 53),(R (R Z5561 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2714 116),Z6740,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3875,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1165,(R Z4905 u86 86),Z1165,Z1165⟩,⟨Z2041,Z5803,Z2041,Z2041⟩,⟨Z2859,(R Z6942 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z469,Z4192,Z469,Z469⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5112 u86 86),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2220,Z6062,Z2220,Z2220⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7142 u47 47) u95 95),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z669,Z4598,Z669,Z669⟩,⟨(R u96 Z1646 96),Z5294,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6410,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3380,(R (R Z7376 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R Z7719 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R Z4823 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,Z5662,Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z328,(R Z3988 u78 78),Z328,Z328⟩,⟨(R u96 Z1217 96),Z4975,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2066,(R (R Z5827 u45 45) u109 109),Z2066,Z2066⟩,⟨(R u57 Z2918 57),(R Z7002 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4248,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5163 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨(R u116 Z3098 116),Z7191,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z735,(R (R Z4644 u45 45) u109 109),Z735,Z735⟩,⟨Z1724,(R (R Z5355 u45 45) u109 109),Z1724,Z1724⟩,⟨(R Z2505 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3427,Z7448,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z4855 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z5704,Z1974,Z1974⟩,⟨(R u53 Z2759 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4088,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1290,(R (R Z5030 u45 45) u109 109),Z1290,Z1290⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5848,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),Z7053,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4376,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5192 u86 86),Z1479,Z1479⟩,⟨(R u106 Z2279 106),Z6274,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3205 u128 128),(R Z7269 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z767,Z4714,Z767,Z767⟩,⟨Z1788,Z5388,Z1788,Z1788⟩,⟨Z2605,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2605,Z2605⟩,⟨Z3530,(R Z7476 u47 47),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7556 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z4757 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z5526,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2698 116),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R (R Z7826 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1102,(R Z4889 u78 78),Z1102,Z1102⟩,⟨Z2024,(R (R Z5789 u45 45) u109 109),Z2024,Z2024⟩,⟨(R u53 Z2821 53),Z6902,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,(R Z5077 u86 86),Z1335,Z1335⟩,⟨(R u106 Z2185 106),Z5990,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4536,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 Z1530 96),(R (R Z5277 u45 45) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2445,(R (R Z6345 u64 64) u128 128),Z2445,Z2445⟩,⟨Z3337,(R Z7350 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R (R Z7656 u46 46) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z942 u27 27),(R (R (R Z4791 u45 45) u78 78) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1909 117),(R (R Z5565 u45 45) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2718 116),(R (R Z6763 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨Z302,Z3879,Z302,Z302⟩,⟨Z1178,(R Z4919 u86 86),Z1178,Z1178⟩,⟨Z2050,Z5813,Z2050,Z2050⟩,⟨(R Z2883 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4217,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5131 u86 86),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2224,(R (R Z6100 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z706,Z4614,Z706,Z706⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5305,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2482,Z6426,Z2482,Z2482⟩,⟨Z3386,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R (R Z7727 u46 46) u47 47),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,(R (R Z5680 u45 45) u109 109),Z1962,Z1962⟩,⟨(R u117 Z2747 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z333,(R (R (R Z4020 u45 45) u78 78) u109 109),Z333,Z333⟩,⟨Z1235,Z4995,Z1235,Z1235⟩,⟨Z2071,(R (R Z5831 u45 45) u109 109),Z2071,Z2071⟩,⟨(R u57 Z2929 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4270,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 Z1433 96),(R (R (R Z5168 u45 45) u86 86) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2247,Z6184,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7199 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z742,(R (R Z4648 u45 45) u109 109),Z742,Z742⟩,⟨Z1744,(R (R Z5365 u45 45) u109 109),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6542,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,(R Z7453 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R (R Z7779 u47 47) u95 95),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R Z4871 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R (R Z5726 u45 45) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2763 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4104,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5034 u45 45) u109 109),Z1305,Z1305⟩,⟨(R u106 Z2163 106),Z5858,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2945 121),(R Z7065 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4398,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u95 95),Z5223,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2284 106),(R Z6284 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3209,(R (R Z7286 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z783 u32 32),Z4732,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1799,(R (R Z5393 u45 45) u109 109),Z1799,Z1799⟩,⟨Z2633,(R (R Z6650 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3545,(R (R Z7483 u46 46) u47 47),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3606,(R Z7574 u46 46),(R u65 Z26 65)⟩,⟨Z877,(R (R Z4764 u78 78) u86 86),Z877,Z877⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5535,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2703 116),Z6725,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z242,Z3860,(R (R Z7836 u64 64) u128 128),Z242⟩,⟨Z1137,(R Z4895 u78 78),Z1137,Z1137⟩,⟨Z2028,(R (R Z5793 u45 45) u109 109),Z2028,Z2028⟩,⟨(R u117 Z2835 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,(R Z4166 u86 86),Z436,Z436⟩,⟨Z1339,(R Z5084 u86 86),Z1339,Z1339⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z7131,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z654,Z4546,Z654,Z654⟩,⟨Z1567,Z5282,Z1567,Z1567⟩,⟨(R Z2449 u109 109),Z6362,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3353,Z7357,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z954 91),(R Z4797 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,Z5583,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R Z6775 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z307,Z3883,Z307,Z307⟩,⟨Z1182,Z4938,Z1182,Z1182⟩,⟨Z2057,(R (R Z5818 u45 45) u109 109),Z2057,Z2057⟩,⟨Z2895,(R (R Z6970 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4222 u45 45) u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5137 u86 86),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7164 u47 47),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z711,(R (R Z4626 u45 45) u109 109),Z711,Z711⟩,⟨Z1659,Z5328,Z1659,Z1659⟩,⟨Z2489,Z6466,Z2489,Z2489⟩,⟨Z3413,(R (R Z7422 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4846 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R (R Z5685 u45 45) u109 109),Z1966,Z1966⟩,⟨(R u117 Z2751 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4052 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),Z5005,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2077,(R (R Z5835 u45 45) u109 109),Z2077,Z2077⟩,⟨(R u121 Z2933 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1439 96),(R Z5174 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2266 u42 42),(R Z6222 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7235 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z752 u95 95),Z4666,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u106 Z1752 106),Z5369,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2560,(R Z6556 u46 46),Z2560,Z2560⟩,⟨Z3472,(R (R Z7458 u47 47) u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3803,(R (R Z7787 u46 46) u95 95),(R u1 Z176 1)⟩,⟨Z1077,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1077,Z1077⟩,⟨Z2008,(R (R Z5730 u45 45) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2784 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4112,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1314,Z5041,Z1314,Z1314⟩,⟨(R u106 Z2169 106),Z5864,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2950 57),Z7076,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4472,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,Z5247,Z1505,Z1505⟩,⟨(R u106 Z2385 106),Z6298,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7298 u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4737 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1808,Z5397,Z1808,Z1808⟩,⟨(R u116 Z2644 116),(R (R Z6669 u64 64) u128 128),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3564,(R Z7508 u46 46),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R (R Z7530 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R Z4747 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨(R u116 Z2649 116),(R (R Z6686 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R (R Z7807 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1092,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1092,Z1092⟩,⟨Z2014,Z5739,Z2014,Z2014⟩,⟨(R u53 Z2807 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4126 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5053,Z1322,Z1322⟩,⟨(R u106 Z2177 106),Z5958,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2974 121),Z7087,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z602,Z4500,Z602,Z602⟩,⟨Z1510,Z5257,Z1510,Z1510⟩,⟨Z2432,Z6322,Z2432,Z2432⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7596 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z911 u86 86),(R Z4773 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5556,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2709 116),Z6734,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z258,Z3868,(R (R (R Z7845 u46 46) u64 64) u128 128),Z258⟩,⟨Z1158,(R Z4901 u78 78),Z1158,Z1158⟩,⟨Z2035,Z5798,Z2035,Z2035⟩,⟨(R u117 Z2846 117),Z6934,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4184 u86 86),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1377 91),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2216,(R (R Z6025 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z3026 121),(R Z7139 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z663,(R (R Z4589 u45 45) u109 109),Z663,Z663⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5289 u45 45) u109 109),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2454,(R (R Z6398 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3373,(R (R Z7367 u47 47) u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z4819 u78 78),Z970,Z970⟩,⟨(R Z1949 u46 46),Z5657,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2739 117),Z6788,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z322,(R (R Z3978 u78 78) u86 86),Z322,Z322⟩,⟨(R Z1207 u32 32),Z4950,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2062,(R (R Z5824 u45 45) u109 109),Z2062,Z2062⟩,⟨(R Z2909 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z523,Z4242,Z523,Z523⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5158 u86 86),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2236,(R Z6160 u47 47),Z2236,Z2236⟩,⟨(R u116 Z3092 116),(R Z7179 u95 95),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z722,(R (R Z4638 u45 45) u109 109),Z722,Z722⟩,⟨(R u65 Z1700 65),Z5338,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3422,(R Z7441 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R Z7759 u46 46),(R u68 Z165 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4852 u78 78),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1971,Z5696,Z1971,Z1971⟩,⟨(R u53 Z2756 53),Z6843,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4076,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R Z5021 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,Z5843,Z2082,Z2082⟩,⟨(R u121 Z2938 121),Z7042,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4308,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R Z5185 u86 86),Z1470,Z1470⟩,⟨(R u106 Z2272 106),Z6256,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7261 u46 46) u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z757 u95 95),Z4686,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1777,Z5383,Z1777,Z1777⟩,⟨(R u116 Z2599 116),(R (R Z6592 u47 47) u95 95),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3505,(R (R Z7467 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7549 u47 47),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z4752 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5521,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2694 116),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1099,(R Z4885 u78 78),Z1099,Z1099⟩,⟨Z2021,Z5749,Z2021,Z2021⟩,⟨(R u53 Z2817 53),(R Z6897 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,(R Z5069 u86 86),Z1329,Z1329⟩,⟨(R u106 Z2181 106),Z5978,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7114 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4518,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1520,Z5264,Z1520,Z1520⟩,⟨Z2436,(R Z6336 u46 46),Z2436,Z2436⟩,⟨Z3319,(R Z7339 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R Z7639 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z916 u86 86),(R Z4785 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1900 117),(R (R Z5562 u45 45) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2715 116),(R Z6744 u46 46),(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3876,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1167,(R Z4907 u86 86),Z1167,Z1167⟩,⟨Z2042,Z5804,Z2042,Z2042⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6943 u47 47),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z470 106),Z4206,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5113 u86 86),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2221,Z6074,Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4602,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1649 96),Z5296,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6412,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7387 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R Z7720 u47 47),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R Z4824 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,(R (R Z5672 u45 45) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2743 117),Z6796,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z329,(R Z3994 u78 78),Z329,Z329⟩,⟨(R u96 Z1226 96),Z4977,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2067,(R (R Z5828 u45 45) u109 109),Z2067,Z2067⟩,⟨(R u57 Z2920 57),(R (R Z7005 u46 46) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4252,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5164 u86 86),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2240,Z6174,Z2240,Z2240⟩,⟨(R Z3101 u128 128),(R Z7193 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z736,(R (R Z4645 u45 45) u109 109),Z736,Z736⟩,⟨(R Z1734 u42 42),Z5356,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2506 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3428,(R Z7449 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3783,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,(R (R Z5717 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2760 53),(R Z6848 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4090 u45 45) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z5031 u45 45) u109 109),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5849,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2942 121),Z7058,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4390 u45 45) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,Z5196,Z1481,Z1481⟩,⟨(R u106 Z2280 106),(R Z6278 u46 46),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3206 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z773,Z4722,Z773,Z773⟩,⟨Z1789,(R (R Z5390 u45 45) u109 109),Z1789,Z1789⟩,⟨Z2611,(R (R Z6626 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3531,(R (R Z7478 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7561 u46 46) u47 47),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),Z5528,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2699 116),Z6716,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R (R Z7827 u46 46) u47 47),(R u65 Z219 65)⟩,⟨Z1129,(R Z4890 u78 78),Z1129,Z1129⟩,⟨Z2025,(R (R Z5790 u45 45) u109 109),Z2025,Z2025⟩,⟨(R u53 Z2822 53),(R Z6908 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4160 u45 45) u86 86) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R Z5079 u86 86),Z1336,Z1336⟩,⟨(R u106 Z2186 106),Z5992,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7124 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4538,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1533,Z5278,Z1533,Z1533⟩,⟨Z2446,(R (R Z6346 u64 64) u128 128),Z2446,Z2446⟩,⟨Z3341,(R (R Z7352 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R Z4792 u78 78),Z944,Z944⟩,⟨(R u117 Z1913 117),Z5568,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),Z6764,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z303,Z3880,Z303,Z303⟩,⟨(R Z1179 u95 95),Z4921,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2052,Z5814,Z2052,Z2052⟩,⟨(R (R Z2884 u52 52) u64 64),Z6964,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4218,Z493,Z493⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5134 u86 86),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2225,Z6106,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7159 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4620,Z707,Z707⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5308,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2484,(R (R Z6446 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3388,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z4842 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R (R Z5681 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z6823,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z4022 u78 78),Z334,Z334⟩,⟨(R u57 Z1242 57),Z4998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R (R Z5832 u45 45) u109 109),Z2072,Z2072⟩,⟨(R u121 Z2930 121),(R Z7019 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z541,Z4278,Z541,Z541⟩,⟨Z1435,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1435,Z1435⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7201 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z744,Z4650,Z744,Z744⟩,⟨(R u106 Z1746 106),Z5366,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z7455 u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3789,(R (R Z7783 u46 46) u95 95),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z4873 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),(R (R Z5727 u45 45) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2780 117),(R (R Z6853 u47 47) u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4106,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1309,(R (R Z5035 u45 45) u109 109),Z1309,Z1309⟩,⟨(R u106 Z2164 106),Z5859,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2946,(R (R Z7067 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),Z4406,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,Z5226,Z1498,Z1498⟩,⟨Z2285,(R (R Z6290 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3211,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4733 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1802,(R (R Z5394 u45 45) u109 109),Z1802,Z1802⟩,⟨(R Z2634 u52 52),(R (R Z6652 u64 64) u128 128),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3547,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R Z7575 u47 47),(R u65 Z27 65)⟩,⟨Z882,(R (R Z4765 u78 78) u86 86),Z882,Z882⟩,⟨(R u68 Z1857 68),Z5538,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2704 116),(R Z6727 u46 46),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z248,Z3861,(R (R Z7837 u46 46) u47 47),Z248⟩,⟨Z1146,(R Z4896 u78 78),Z1146,Z1146⟩,⟨Z2029,(R (R Z5794 u45 45) u109 109),Z2029,Z2029⟩,⟨(R u117 Z2836 117),(R Z6923 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,(R Z4170 u86 86),Z440,Z440⟩,⟨Z1340,(R Z5086 u86 86),Z1340,Z1340⟩,⟨Z2191,Z6010,Z2191,Z2191⟩,⟨(R u57 Z3002 57),(R Z7133 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z655,Z4548,Z655,Z655⟩,⟨Z1568,Z5284,Z1568,Z1568⟩,⟨(R Z2450 u109 109),Z6370,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3355,(R Z7358 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z956,(R Z4798 u78 78),Z956,Z956⟩,⟨Z1937,Z5584,Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z315,Z3884,Z315,Z315⟩,⟨Z1183,(R (R Z4944 u45 45) u109 109),Z1183,Z1183⟩,⟨Z2058,(R (R Z5819 u45 45) u109 109),Z2058,Z2058⟩,⟨(R u116 Z2897 116),Z6976,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4224 u45 45) u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R (R Z5140 u45 45) u86 86) u109 109),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z7166 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z713,(R (R Z4628 u45 45) u109 109),Z713,Z713⟩,⟨(R u1 Z1663 1),Z5331,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z6470,Z2491,Z2491⟩,⟨Z3415,Z7428,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,(R (R Z7747 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z4847 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1967,(R (R Z5686 u45 45) u109 109),Z1967,Z1967⟩,⟨(R u117 Z2752 117),(R Z6835 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4056,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),Z5007,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,(R (R Z5836 u45 45) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2934 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4294,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z5176 u86 86),Z1447,Z1447⟩,⟨(R Z2268 u42 42),(R (R Z6230 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3158,(R (R Z7237 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z753,Z4668,Z753,Z753⟩,⟨(R u106 Z1755 106),Z5370,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2581 u52 52),(R Z6558 u47 47),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3489,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3805,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u1 Z180 1)⟩,⟨Z1082,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1082,Z1082⟩,⟨Z2009,(R (R Z5731 u45 45) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2785 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4116,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z5043,Z1316,Z1316⟩,⟨(R u106 Z2173 106),Z5865,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2951 57),Z7077,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4478,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,(R (R Z5250 u45 45) u109 109),Z1506,Z1506⟩,⟨(R u106 Z2386 106),Z6302,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7301,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z793,(R Z4739 u78 78),Z793,Z793⟩,⟨Z1813,Z5398,Z1813,Z1813⟩,⟨(R u116 Z2645 116),(R (R Z6670 u64 64) u128 128),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3566,(R (R Z7511 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41019 ok41019)
