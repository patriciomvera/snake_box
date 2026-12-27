import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34807 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 117656804606038) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 102261427306554) (lf 118211393151171) (lf 118211393151171)) (node (lf 64328208785445) (lf 1044959921273897028) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1384593) (lf 3227993) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 963864884028997660) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 6845923418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 138547525812229) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 136347495727132) (lf 1466531) (lf 1466531)) (node (lf 14832787653) (lf 1022421578950361108) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 1153029267886997542) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404369013426366930962) (lf 1135002772535476270) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150619963546) (lf 9371873826633658515502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 1022435873675477028) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718))) (node (node (node (lf 1204359) (lf 3440943) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 6711623685) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 963882477289128012) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 1022438076188426328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 1135002771930857500) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945543) (lf 9372081032898448162936) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040730801) (lf 1153011674492731412) (lf 16040730801) (lf 16040730801))) (node (node (lf 7748434236364146507923) (lf 9060433948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854576788) (lf 124807187447830) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783959) (lf 1153043562209460272) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164980977407000588) (lf 1144013270325116980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705583) (lf 9298276001523035996206) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 140752723427366) (lf 16980353229) (lf 16980353229)) (lf 3187075))) (node (node (node (lf 1351813) (lf 3522875) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 136347495727109) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 9372081008709192351820) (lf 6107521091) (lf 6107521091)) (node (lf 811051) (lf 7674485122781442850828) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 3506539) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904783) (lf 102261292744732) (lf 105015105904783) (lf 105015105904783)) (node (lf 1513254010252525640) (lf 1022435872064864268) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958547) (lf 846766900636844064) (lf 958547) (lf 958547))) (node (node (lf 1237139) (lf 139646432673797) (lf 1237139) (lf 1237139)) (node (lf 855785096216887446) (lf 9371909854331165917228) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653084887) (lf 1022421579353014298) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445854497302812229816) (lf 140750643232836) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966546575) (lf 963882476215304197) (lf 14966546575) (lf 14966546575)) (node (lf 175926021652512) (lf 9298122882434240004148) (lf 175926021652512) (lf 175926021652512)) (node (lf 14967087321) (lf 1022421581366280248) (lf 14967087321) (lf 14967087321)) (lf 3244301))) (node (node (node (lf 204817) (lf 3227975) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 139646433280007) (lf 12550774955) (lf 12550774955)) (node (lf 59929625468941) (lf 9298276019115222040654) (lf 59929625468941) (lf 59929625468941)) (node (lf 1663147) (lf 8117423153333391573004) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 113256543404060) (lf 11879702697) (lf 11879702697)) (node (lf 1712333) (lf 1022425976594284558) (lf 1712333) (lf 1712333)) (node (lf 2023635) (lf 6789194542823244169252) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 7527109347266800336942) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248486510664) (lf 1022425977802244128) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1711436586065690716) (lf 1153043563685855302) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1319065) (lf 963883578881130574) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14564335777) (lf 124809335242844) (lf 14564335777) (lf 14564335777)) (lf 3211543)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 117656670486614) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583378350214) (lf 1144016568390041658) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 107598678058756990325784612) (lf 1022435875957178438) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 130304812916909) (lf 1116987273641295900) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898083468) (lf 136347495743578) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 98964972404764) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 138546787434524) (lf 1482805) (lf 1482805)) (node (lf 16443449541) (lf 1022435872601735188) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 882808892869345328) (lf 16980549813) (lf 16980549813))) (node (node (lf 102264984453258) (lf 837768495663366196) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 9298122879135705120814) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584825608357357961242) (lf 140752723410980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445881521099197104318))) (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 6845841413) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 112156897656908) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 140754334449752) (lf 16712016073) (lf 16712016073))) (node (node (lf 13624369291) (lf 3457381) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 927840484519739420) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 1022401787203895308) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248886993) (lf 1153022669609173012) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182728842672787832836) (lf 9060515868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606359) (lf 918828888023990316) (lf 12416606359) (lf 12416606359)) (node (lf 52232775721031) (lf 1022435872735952918) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 7231979461982978293816) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112091) (lf 102263507599418) (lf 12819112091) (lf 12819112091)) (node (lf 12819325103) (lf 918833286070501428) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451407) (lf 1022421580829409328) (lf 69825364451407) (lf 69825364451407)) (lf 3416479))) (node (node (node (lf 188423) (lf 3440961) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 138547391594596) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 9150548944137946316878) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 8559955859918876213260) (lf 1941731) (lf 1941731))) (node (node (lf 43433863553039) (lf 3359091) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 1144016568389681180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513254010252492816) (lf 140752723214348) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974899) (lf 1153018272367902752) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 783720902088310828) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 1144008871808548908) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 118211661586583) (lf 1022435873004388378) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 140752253845596) (lf 2056315) (lf 2056315))) (node (node (lf 14966841495) (lf 112159112331340) (lf 14966841495) (lf 14966841495)) (node (lf 1597507) (lf 1116991671688183860) (lf 1597507) (lf 1597507)) (node (lf 14967054545) (lf 1022435875017654328) (lf 14967054545) (lf 14967054545)) (lf 3211535))) (node (node (node (lf 598041) (lf 3457357) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 1135043453861691399) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 117654590013526) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 8191291194421656813580) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 117653784674332) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712273) (lf 1022439170734014478) (lf 1712273) (lf 1712273)) (node (lf 2056371) (lf 140750106165284) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 918829990421299246) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 1022439171941974048) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513900345131228) (lf 1153049062854688862) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3422855203) (lf 113258758094926) (lf 3422855203) (lf 3422855203)) (node (lf 13758963909) (lf 9298086856935755857978) (lf 13758963909) (lf 13758963909)) (node (lf 999920078052524192) (lf 17181409403) (lf 999920078052524192) (lf 999920078052524192)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1135024762163740677) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416071) (lf 7896134317226884448332) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 140752723689542) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 837765192095219740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 1144050653250650202) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958063) (lf 1153030365788028942) (lf 1958063) (lf 1958063))) (node (node (lf 3422773267) (lf 112155286536197) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530132) (lf 1144052852273938460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832672917) (lf 140752723279892) (lf 14832672917) (lf 14832672917)) (node (lf 8121147495) (lf 7305793455477668479024) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 98964972798004) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913260) (lf 1116988373153300526) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810525) (lf 124807187578918) (lf 1810525) (lf 1810525)) (lf 17249067257))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 138546787336197) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 1144026463994593356) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 140754334482524) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122137102) (lf 98962892029980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297862) (lf 1022413881831981068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153052362330144976) (lf 1153025968144105492) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12147925139) (lf 136347495137285) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 7896134299634698403884) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 140752723296278) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 1153035866164822072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966595735) (lf 1116994971095728186) (lf 14966595735) (lf 14966595735)) (node (lf 17114325167) (lf 927840485325258804) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1022435874480783408) (lf 14967038159) (lf 14967038159)) (lf 3178761))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 3020251171) (lf 139647037456484) (lf 3020251171) (lf 3020251171)) (node (lf 44535388921925) (lf 113256543502414) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958115) (lf 7010501415318493364236) (lf 1958115) (lf 1958115))) (node (node (lf 9961593105863934074886) (lf 3375481) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959233624260750) (lf 112156897542172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858316945) (lf 1022401787338113038) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 140750106132512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 963864887183458348) (lf 2214797333) (lf 2214797333)) (node (lf 8120639541) (lf 1135001672419688492) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 1022407286104293408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 7969876249829001691198) (lf 1007675) (lf 1007675))) (node (node (lf 999903581619568790) (lf 1117004866700378188) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13356277955) (lf 1144013269855141940) (lf 13356277955) (lf 13356277955)) (node (lf 17248805025) (lf 140749837197368) (lf 17248805025) (lf 17248805025)) (lf 3326223))) (node (node (node (lf 1253511) (lf 3178833) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 1144052852743716988) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1135024762163855446) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1153003977508569102) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 1135024762163740700) (lf 3959840803) (lf 3959840803)) (node (lf 6107586579) (lf 1022399588717477908) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 1153025969217847332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 963865983540641799) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751532957843482) (lf 918829987535618094) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885015) (lf 1022408385884373028) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 55528357404707) (lf 1135020364117164037) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630151028807) (lf 9150548933142830039098) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153042465383121056) (lf 1022439173955239998) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1144031961552699397) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286981) (lf 9150512914241415659596) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022439175163199568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3244383) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 95663551791132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1144050653250650212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040927441) (lf 1153043559927758862) (lf 16040927441) (lf 16040927441))) (node (node (lf 14161191059) (lf 113258757996572) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 9371729710346070769708) (lf 103916265447573) (lf 103916265447573)) (node (lf 990910679371776148) (lf 1022407285433204758) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798679) (lf 1153030368069730352) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521685) (lf 1116991671687872519) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 1135002771931299886) (lf 1564735) (lf 1564735)) (node (lf 68725718491165) (lf 1022435873809694758) (lf 68725718491165) (lf 68725718491165)) (lf 17249050873))) (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 139647037456474) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1135019264605732940) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 140753059471464) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3309929) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 918836583665713180) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 1022421578413490188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153052362061512880) (lf 1153018271965249562) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1252013892092182534) (lf 138546786828293) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12013854871) (lf 963864884297777196) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038389123694614) (lf 1022408385213284378) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956054201) (lf 882809993186279486) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403111055) (lf 1144016568860000314) (lf 10403111055) (lf 10403111055)) (node (lf 4228259873) (lf 9371873829932193398836) (lf 4228259873) (lf 4228259873)) (node (lf 1827023) (lf 140749300326448) (lf 1827023) (lf 1827023)) (lf 3293449))) (node (node (node (lf 204807) (lf 3293509) (lf 204807) (lf 204807)) (node (lf 3959775267) (lf 138547391594598) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140421) (lf 1135020364117344334) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 855787292689154060) (lf 1859787) (lf 1859787))) (node (node (lf 13892706443) (lf 3473785) (lf 13892706443) (lf 13892706443)) (node (lf 3288719401) (lf 1144026463994478620) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 1022413881966198798) (lf 14027448465) (lf 14027448465)) (node (lf 2007251) (lf 1153029267484344352) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 94566926303276) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 7896017207143898185774) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 124807187529760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8191291225207982391364) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 7896125300132025040954) (lf 14161633475) (lf 14161633475)) (node (lf 17248788689) (lf 124807724630084) (lf 17248788689) (lf 17248788689)) (lf 3277077))) (node (node (node (lf 1253509) (lf 3342673) (lf 1253509) (lf 1253509)) (node (lf 11068532859376786292748) (lf 810742494416699420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 1144031961552830550) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 8191102044336818536462) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 136347495645212) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1022408384810631188) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 1153022670817132582) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437539397643) (lf 95666437931054) (lf 32437539397643) (lf 32437539397643)) (node (lf 103916399648923) (lf 7896134300734210031662) (lf 103916399648923) (lf 103916399648923)) (node (lf 2040025) (lf 138001327095844) (lf 2040025) (lf 2040025)) (lf 14093884496544902529118)) (node (node (lf 88253503491431971867082756) (lf 1144027564110495822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 102261427224634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1022431477776384068) (lf 1859779) (lf 1859779)) (lf 3178785))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 117654455762949) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1135009369001066554) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 140752723673156) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646737) (lf 3277145) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 94564040146972) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 136347495727194) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 1153022669206519822) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 138547391594503) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 138546787418140) (lf 1466515) (lf 1466515)) (node (lf 14832787605) (lf 1022424877485293588) (lf 14832787605) (lf 14832787605)) (node (lf 2040053) (lf 1153043561538371622) (lf 2040053) (lf 2040053))) (node (node (lf 10404369013426366930954) (lf 1135002772669693998) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9224218816401005428890) (lf 963865983809404974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 1022438072698765348) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106334))) (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 8926298202) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9150548943038434689100) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 1022439175700070488) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3375461) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1144009971319816220) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 1022395190134030348) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906709681) (lf 846773496901402644) (lf 15906709681) (lf 15906709681))) (node (node (lf 1220629) (lf 6711115781) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371756731943835041836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 1153049059767681072) (lf 2089207) (lf 2089207))) (node (node (lf 10478164982626875768844) (lf 1144013270459334708) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325103) (lf 9372062977818008420398) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 140754334040102) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 136348368306276) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 963883575995449422) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 6051198665889813790732) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 3539307) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 102261426962460) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 1022438071088152588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 7010501426313609642016) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 139646903238684) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270054) (lf 94564711612460) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881943) (lf 1022424877887946778) (lf 122610110881943) (lf 122610110881943)) (node (lf 9187586568371679461560) (lf 140750777450566) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966841499) (lf 963882479369502796) (lf 14966841499) (lf 14966841499)) (node (lf 175926021586976) (lf 9371909858729212428340) (lf 175926021586976) (lf 175926021586976)) (node (lf 14967087313) (lf 1022424879901212728) (lf 14967087313) (lf 14967087313)) (lf 3260685))) (node (node (node (lf 335889) (lf 3260743) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 139647037456486) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 9372062995410194464846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023323630321834) (lf 8191210129628363997196) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 1117005965339246620) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1022431474152505358) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 1153018272636338212) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1144008872412823596) (lf 14563877015) (lf 14563877015)) (node (lf 136901614280873) (lf 7600896323561772761134) (lf 136901614280873) (lf 136901614280873)) (node (lf 1549287205854838808) (lf 1022431475360464928) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050675347548) (lf 8191345275000580702288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319057) (lf 963883575726948359) (lf 1319057) (lf 1319057)) (node (lf 11953940559313576148996) (lf 7896134307331279798330) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248755873) (lf 124809469460574) (lf 17248755873) (lf 17248755873)) (lf 3227927)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 117656804704342) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583311200390) (lf 9298276008120105762874) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 107598678076771388835266596) (lf 1022438074980466758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1135001672419213340) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 138546787434586) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7305793436785970806798) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 98965106622492) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 139646433280028) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564237461) (lf 1022438071625023508) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 140750106263600) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 918833288956182580) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021037) (lf 9371909855430677545006) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825608357357895706) (lf 140754334023716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9408965512754617893054))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 8926314586) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 112157031874636) (lf 14027399365) (lf 14027399365)) (node (lf 16712016041) (lf 1022439175968505948) (lf 16712016041) (lf 16712016041))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 963869282075574300) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609439695047) (lf 1022405085738827788) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248886961) (lf 855787293226024980) (lf 17248886961) (lf 17248886961))) (node (node (lf 10182836929063844724740) (lf 6845333509) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 9150503889449974857772) (lf 12819308711) (lf 12819308711)) (node (lf 52232775720983) (lf 1022438071759241238) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 8191210153817619808312) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595739) (lf 102263507681338) (lf 14966595739) (lf 14966595739)) (node (lf 140200551866543) (lf 9298077846437966217268) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 1022424879364341808) (lf 69825364418639) (lf 69825364418639)) (lf 3514795))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 139646433263621) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 9298122896727891165262) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 6051252709085342334988) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3424627) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 927853678659469340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513254010118275088) (lf 140754333827084) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 811091) (lf 8191183119025716002848) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 810742499852582956) (lf 2214797335) (lf 2214797335)) (node (lf 1107989973884518550) (lf 1116987273641754668) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976533143) (lf 1022438072027676698) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 140752388063326) (lf 1024123) (lf 1024123))) (node (node (lf 14966841487) (lf 112159246549068) (lf 14966841487) (lf 14966841487)) (node (lf 4765294659) (lf 1135006070466101300) (lf 4765294659) (lf 4765294659)) (node (lf 17248805081) (lf 1022438074040942648) (lf 17248805081) (lf 17248805081)) (lf 3244303))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1144050653720461432) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1117010363385856086) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 8191345237617185357836) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 117654455762972) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1044959917650018318) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7231979450987862016036) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 927837189676056622) (lf 12416458905) (lf 12416458905)) (node (lf 32439015923739) (lf 9297996778346138517550) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248486395928) (lf 1044959918857977888) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 9445872513900345131196)) (node (node (lf 11208532131) (lf 113256409186309) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 9371873833230728282170) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153043565163249824) (lf 17181925564) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 1135024762768031830) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 927853679464792140) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 140754334302278) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3178845) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 918829986595848220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104534031) (lf 1144052852273938522) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718415) (lf 8117504219226196017166) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 112159112134684) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741415444) (lf 7895990184446622285868) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16443482261) (lf 140754333892628) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 7674728336952530599984) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 98962757812231) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198964) (lf 1135002771931217966) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718605901) (lf 1022424878693253158) (lf 68725718605901) (lf 68725718605901)) (lf 17249067257))) (node (node (node (lf 1089541) (lf 3309881) (lf 1089541) (lf 1089541)) (node (lf 3825606697) (lf 138547391594586) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 112157031956556) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 1044959923018727518) (lf 1007725) (lf 1007725))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510375) (lf 1116991671687872540) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 1022418279878557708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362330144944) (lf 1153018271696814102) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12147957909) (lf 136348368306204) (lf 12147957909) (lf 12147957909)) (node (lf 16577405095) (lf 927836087278747692) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038939215151174) (lf 140754333909014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238713) (lf 1153042463234687032) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819112079) (lf 1135009369605242938) (lf 12819112079) (lf 12819112079)) (node (lf 2089151) (lf 927840486130565172) (lf 2089151) (lf 2089151)) (node (lf 17114587351) (lf 1022438073504071728) (lf 17114587351) (lf 17114587351)) (lf 3211529))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 136348368306278) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688581) (lf 1117005965339344974) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056431) (lf 1153011673955860492) (lf 2056431) (lf 2056431))) (node (node (lf 9961593105863866925062) (lf 3408249) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 112157031759900) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1022405085873045518) (lf 14027448521) (lf 14027448521)) (node (lf 2023669) (lf 7231979448788838760480) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 94566926204972) (lf 3825410069) (lf 3825410069)) (node (lf 8120639529) (lf 1144008871808647212) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 1022408385615937568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1153042463637340222) (lf 2072827) (lf 2072827))) (node (node (lf 999903581619568782) (lf 1117004865827602439) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13624713411) (lf 1144013269855158324) (lf 13624713411) (lf 13624713411)) (node (lf 14832836817) (lf 140752723574840) (lf 14832836817) (lf 14832836817)) (lf 3178773))) (node (node (node (lf 1384583) (lf 3211601) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 1144052852273938439) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1144031961552814166) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072813) (lf 7674566188674247294990) (lf 2072813) (lf 2072813))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1144031961552699420) (lf 3959840787) (lf 3959840787)) (node (lf 1761491) (lf 1022401787740766228) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 1153029267752779812) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 963865986829303854) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 9150503890549486485550) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384921) (lf 1022413883442593828) (lf 14564384921) (lf 14564384921)) (lf 69826975227999)) (node (node (lf 55528357437477) (lf 1135020364721520718) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834057990211) (lf 9298122885732774887482) (lf 47834057990211) (lf 47834057990211)) (node (lf 827491) (lf 1044959920871243838) (lf 827491) (lf 827491)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 1144031962022789206) (lf 11342766243) (lf 11342766243)) (node (lf 7047028805) (lf 9298086866831360507980) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1044959922079203408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403029131) (lf 3277151) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 95664222879772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 1144052852273938532) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927409) (lf 1153049057485979662) (lf 16040927409) (lf 16040927409))) (node (node (lf 10403111059) (lf 117656804573212) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 7600869300864496861228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691476) (lf 1022408384944848918) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114800375) (lf 1153035865627951152) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129505521677) (lf 1135006070465789957) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 1144009971320258606) (lf 4228341807) (lf 4228341807)) (node (lf 1567303803656044572) (lf 1022438072832983078) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 2105597))) (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 6845923333) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1144026463994691660) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 140754334580840) (lf 909387) (lf 909387))) (node (node (lf 112709673787531) (lf 3359083) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 927843783054671900) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 1022424876948422668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153051262549885104) (lf 140750106083354) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10256777027746147745798) (lf 138547391594524) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 963864884968865836) (lf 12819161239) (lf 12819161239)) (node (lf 122610110882003) (lf 1022413882771505178) (lf 122610110882003) (lf 122610110882003)) (node (lf 136904835801273) (lf 990896384243367998) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12819062935) (lf 1144016568389681159) (lf 12819062935) (lf 12819062935)) (node (lf 3825606689) (lf 963869282344288308) (lf 3825606689) (lf 3825606689)) (node (lf 2089183) (lf 140752723509296) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 335879) (lf 3342661) (lf 335879) (lf 335879)) (node (lf 3959775243) (lf 138547525812326) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 1144027563506303054) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 936852085981970444) (lf 1859755) (lf 1859755))) (node (node (lf 13892968591) (lf 3539321) (lf 13892968591) (lf 13892968591)) (node (lf 3288719377) (lf 963883575726948380) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 1022418280012775438) (lf 14027448465) (lf 14027448465)) (node (lf 2007219) (lf 1153043561135718432) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 1116987274514333740) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 810743596478529582) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1022421579755667488) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 8191345268403510935620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214830105) (lf 1144026463994478597) (lf 2214830105) (lf 2214830105)) (node (lf 8338874188302428700867) (lf 918836584605384762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832771233) (lf 124807858847814) (lf 14832771233) (lf 14832771233)) (lf 3293461))) (node (node (node (lf 1384581) (lf 3424599) (lf 1384581) (lf 1384581)) (node (lf 11068532857727317475340) (lf 837764092583575580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 9298276023513268551766) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 1153012773601722382) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 138546787336220) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1022413882368851988) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 140750106181670) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738724379) (lf 95666572148782) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 927837186790375470) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777817) (lf 1022424878559035428) (lf 1777817) (lf 1777817)) (lf 14093884496544902529086)) (node (node (lf 88255274378863047984037892) (lf 117653784674309) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1116994970223067194) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1022435875822960708) (lf 1859747) (lf 1859747)) (lf 3211553))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 117656670470230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 927851487757353094) (lf 1144016568390025274) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 107598678076773038304280612) (lf 140754334285892) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1384601) (lf 3342681) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 94564711235612) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 138546787418202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 140750105985038) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 95666437472284) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 139646433263644) (lf 12550824099) (lf 12550824099)) (node (lf 14832836805) (lf 1022425976996937748) (lf 14832836805) (lf 14832836805)) (node (lf 16712114357) (lf 8191183127821809025072) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 1144009971790233646) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 963865984614711342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52233044189211) (lf 1022439172210409508) (lf 52233044189211) (lf 52233044189211)) (lf 9445881521099734106302))) (node (node (node (lf 1204363) (lf 3522863) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 6711623687) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 9298122895628379537484) (lf 14027399367) (lf 14027399367)) (node (lf 13282196222757367775272) (lf 1044959922616074328) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624270987) (lf 3391845) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 837768490630152220) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 1022398488668962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919761) (lf 8117360107336654782484) (lf 17248919761) (lf 17248919761))) (node (node (lf 29139004497941) (lf 8926298140) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 837764095402262572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721043) (lf 1022425977131155478) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023639) (lf 855787295641944120) (lf 2023639) (lf 2023639))) (node (node (lf 10805797015) (lf 918836587491065914) (lf 10805797015) (lf 10805797015)) (node (lf 1564859) (lf 9372080992216517935150) (lf 1564859) (lf 1564859)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (lf 3260675))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 136347495727111) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 963883576666538062) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 6493920523659648335884) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458745999) (lf 1116994970222805020) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396576851988690042896) (lf 1022439170599796748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 1153011675298037792) (lf 974947) (lf 974947))) (node (node (lf 1761431) (lf 139646432673799) (lf 1761431) (lf 1761431)) (node (lf 1107989974287270038) (lf 94564845830188) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441649815) (lf 1022425977399590938) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 140751448539216) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12819030159) (lf 112159112249420) (lf 12819030159) (lf 12819030159)) (node (lf 1441185969377509408) (lf 98962758123572) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17248805085) (lf 1022425979412856888) (lf 17248805085) (lf 17248805085)) (lf 3326221))) (node (node (node (lf 598033) (lf 3293511) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 1135043453861691397) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 9372081009808703979598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1153025967607234572) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 1135020364117164060) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 1022435872199081998) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 846777896021721124) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 810743599364210734) (lf 10805780629) (lf 10805780629)) (node (lf 136901614280857) (lf 7896044228741662457902) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549304248486510616) (lf 1022435873407041568) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141304224522429) (lf 1153043564356943952) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 963883579015348302) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 927843783860142138) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17248690337) (lf 127558584074344) (lf 17248690337) (lf 17248690337)) (lf 3277079)))) (node (node (node (node (lf 286731) (lf 3162407) (lf 286731) (lf 286731)) (node (lf 810742502202318980) (lf 1117010364258517078) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 9372062984415078187066) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1022439174492110918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 1144008871808172060) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 139646433280090) (lf 52232238784583) (lf 52232238784583)) (node (lf 2089199) (lf 1153029266276384782) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 102258473926661) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1135043453861691420) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 1022439171136667668) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 8191210149419573297200) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 963869285229969460) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971885) (lf 95664223240238) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584816600607743361050) (lf 1022413883576811558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17249067261))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 136347495645189) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1117004865827717196) (lf 14564270277) (lf 14564270277)) (node (lf 136355079848104) (lf 1044959922884509788) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 98962086723612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 1022407284762116108) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638077617) (lf 140750106034196) (lf 15638077617) (lf 15638077617))) (node (node (lf 10182836931263069331460) (lf 8926314524) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819308695) (lf 9298077842039919706156) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 1022439171270885398) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 1153025970560024632) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805764239) (lf 102263507697722) (lf 10805764239) (lf 10805764239)) (node (lf 17114325179) (lf 9371864822732938641460) (lf 17114325179) (lf 17114325179)) (node (lf 1576312102422495310) (lf 1022425978875985968) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3547567))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 139646903238756) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 9371909873022863589454) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941707) (lf 7674566187574735667212) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3539315) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 963882476215304220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 1022398488803180558) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 1153022670414479392) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 837764097616855084) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 1135001672419672108) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1022439171539320858) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 140753059151976) (lf 1040507) (lf 1040507))) (node (node (lf 855771900466610318) (lf 112159112347724) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5033730115) (lf 1144013269855060020) (lf 5033730115) (lf 5033730115)) (node (lf 14967054497) (lf 1022439173552586808) (lf 14967054497) (lf 14967054497)) (lf 3260687))) (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 1144050653854679160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1135024762163773526) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 7231790287708884205582) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 117654589980700) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 140752723230734) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7674701308757696561188) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 963865983540641797) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909034) (lf 9371783754641110941742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777879) (lf 140752723378208) (lf 1777879) (lf 1777879)) (lf 9445872513900345000124)) (node (node (lf 8338730055520019054755) (lf 113258623975502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 963872580879171642) (lf 1630279) (lf 1630279)) (node (lf 1153043565163184288) (lf 1022424880303865918) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3195163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1135024762163740679) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 927853680135880780) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1022435876628267088) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3244381) (lf 2885804043) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 927837185984806940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 138546787434596) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 1153035863346249742) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 112159246352412) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 783720899873718316) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443285653) (lf 1022401787874983958) (lf 16443285653) (lf 16443285653)) (node (lf 8523800679) (lf 8117450194722365145136) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069837) (lf 98964972814388) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150198956) (lf 1144009971320176686) (lf 138551150198956) (lf 138551150198956)) (node (lf 51133398229021) (lf 1022425978204897318) (lf 51133398229021) (lf 51133398229021)) (lf 2105599))) (node (node (node (lf 106501) (lf 3326265) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 138547525812314) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1135019264605716556) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 140752723886174) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 1135006070465789980) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 124807187365900) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1071986469257216176) (lf 140750106050582) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 810731505810817156) (lf 136347495137287) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 9298086849239174463532) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215151126) (lf 1022405086678351898) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185305) (lf 1153043562746331192) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966595727) (lf 1135009369739460666) (lf 14966595727) (lf 14966595727)) (node (lf 4228325425) (lf 9150512901047276126260) (lf 4228325425) (lf 4228325425)) (node (lf 1827031) (lf 1022439173015715888) (lf 1827031) (lf 1827031)) (lf 3227913))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 136347495743495) (lf 3020251147) (lf 3020251147)) (node (lf 42336231399437) (lf 1135020364117262414) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 1153018271025725452) (lf 1958091) (lf 1958091))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 26941189365801) (lf 1117004865827602460) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448521) (lf 1022407284896333838) (lf 14027448521) (lf 14027448521)) (node (lf 2056437) (lf 8191210140623480274976) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 94566926286892) (lf 5972893717) (lf 5972893717)) (node (lf 8120639513) (lf 9372062976718496792620) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 1022413883174158368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1153043563148984382) (lf 2089211) (lf 2089211))) (node (node (lf 999903581619536014) (lf 1117004866834595916) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 13624729795) (lf 9372062981116543303732) (lf 13624729795) (lf 13624729795)) (node (lf 17248788697) (lf 140754334187576) (lf 17248788697) (lf 17248788697)) (lf 3195157))) (node (node (node (lf 1646727) (lf 3244369) (lf 1646727) (lf 1646727)) (node (lf 11068262641749675245580) (lf 1144052852877934716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 1117010363385954390) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 1153011674090078222) (lf 1941709) (lf 1941709))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 11289668610479358230546) (lf 6711623708) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728707) (lf 1022405086275698708) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 8191147093527231856678) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437539397651) (lf 95666437832750) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124557991190806554) (lf 9298077843139431333934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043033) (lf 1022418281489170468) (lf 136903762043033) (lf 136903762043033)) (lf 69826975096895)) (node (node (lf 55528894308389) (lf 1135020364855738446) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 9371909862027747311674) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 140754334236734) (lf 843875) (lf 843875)) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1144031961552699399) (lf 11745435815) (lf 11745435815)) (node (lf 5973352521) (lf 9371873843126332932172) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 140752723771472) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 95664357097500) (lf 1433647) (lf 1433647)) (node (lf 122609573945547) (lf 1144050653250650214) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248936145) (lf 7231844334202947633172) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013756563) (lf 6040027141) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 810742496966901804) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070428668052) (lf 1022413882503069718) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130775) (lf 1153040263674527792) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 1135006071070359604) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 1135002771931316270) (lf 8523341883) (lf 8523341883)) (node (lf 1810637) (lf 1022439172344627238) (lf 1810637) (lf 1810637)) (lf 2105593))) (node (node (node (lf 1155205) (lf 3473723) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 8926314596) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 9298276018015710412876) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355))) (node (node (lf 112711552835723) (lf 3391851) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 963872580610506780) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1022425976460066828) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1153025968546758682) (lf 974965) (lf 974965))) (node (node (lf 1252047977019793414) (lf 138546786828295) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16577454231) (lf 963864885103083564) (lf 16577454231) (lf 16577454231)) (node (lf 119311441748119) (lf 1022418280818081818) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 999903583498125374) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14966546583) (lf 927853682350473292) (lf 14966546583) (lf 14966546583)) (node (lf 1441185969377509408) (lf 963869283149594676) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14967038159) (lf 140754334122032) (lf 14967038159) (lf 14967038159)) (lf 3178765))) (node (node (node (lf 598023) (lf 3162439) (lf 598023) (lf 598023)) (node (lf 11745468587) (lf 139646433280005) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140365) (lf 1135020364117360718) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 140750105968652) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 113255738097692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 124807187382286) (lf 14027432137) (lf 14027432137)) (node (lf 2056439) (lf 7010510435711887654948) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 1135001672419213317) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 9297969756748374245422) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 1022424878290599968) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436586065756268) (lf 8117504250012521594950) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214830097) (lf 1144026464464650316) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 918836585276473402) (lf 1613893) (lf 1613893)) (node (lf 17248788641) (lf 124808529936464) (lf 17248788641) (lf 17248788641)) (lf 3326229))) (node (node (node (lf 1646725) (lf 3178841) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786243596) (lf 918828887084204060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306960629901) (lf 9372062999808240975958) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 7231916388498450808846) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 9060515845) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 139646433181724) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 1022418280415428628) (lf 14564352197) (lf 14564352197)) (node (lf 8389566517) (lf 8191210143922015158310) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 1116988374025961518) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 9150512897748741242926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 1022425978070679588) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902398014)) (node (node (lf 88255274414891845003001860) (lf 117656670388310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 1135009369000984634) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 1022438074846249028) (lf 57731139018789) (lf 57731139018789)) (lf 3244321))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 774711505958748292) (lf 117656804687958) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 963880284776317062) (lf 1135009369001082938) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 107598382910851810972958756) (lf 1022431477910601798) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1646745) (lf 3359067) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 94564845453340) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 139646433263706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 8191210130727875624974) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 95666571690012) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 136347495743516) (lf 12550824083) (lf 12550824083)) (node (lf 14832836757) (lf 1022431474555158548) (lf 14832836757) (lf 14832836757)) (node (lf 2072821) (lf 1153022671488221232) (lf 2072821) (lf 2072821))) (node (node (lf 12550627467) (lf 1144009971924451374) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 9150548926545760272430) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825608357357961290) (lf 1044959919126413348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445881521099733975230))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 9060515930) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 9371909871923351961676) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757233557544) (lf 140752723837016) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476885643) (lf 3424613) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743847) (lf 918833285130780700) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609573945487) (lf 1022399588180606988) (lf 122609573945487) (lf 122609573945487)) (node (lf 17248919729) (lf 1153018271562596372) (lf 17248919729) (lf 17248919729))) (node (node (lf 83417800140907063963435012) (lf 6711115783) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308723) (lf 9371783753541599313964) (lf 12819308723) (lf 12819308723)) (node (lf 48934106587207) (lf 1022431474689376278) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 140750106329144) (lf 2039929) (lf 2039929))) (node (node (lf 10805797007) (lf 963872583764852794) (lf 10805797007) (lf 10805797007)) (node (lf 17114325179) (lf 9371783757939645825076) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451415) (lf 124807187660848) (lf 69825364451415) (lf 69825364451415)) (lf 3326211))) (node (node (node (lf 122887) (lf 3408193) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 138546787418117) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 963883576800755790) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 7231790286609372577804) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 1135009369000722460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513254010252525584) (lf 1044959917515800588) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974931) (lf 8191147090228696973344) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 139647037456412) (lf 1253401) (lf 1253401)) (node (lf 1107986675349635222) (lf 1135001672419590188) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415255) (lf 1022431474957811738) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 140751985410136) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14966513807) (lf 112156897542149) (lf 14966513807) (lf 14966513807)) (node (lf 175925618933792) (lf 98962892341300) (lf 175925618933792) (lf 175925618933792)) (node (lf 14967087265) (lf 1022431476971077688) (lf 14967087265) (lf 14967087265)) (lf 3162383))) (node (node (node (lf 335897) (lf 3342663) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 1135043454465704056) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 117654455795798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 8191237151226128269324) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 1144027563506122780) (lf 11879686289) (lf 11879686289)) (node (lf 1712329) (lf 1022438071222370318) (lf 1712329) (lf 1712329)) (node (lf 2056403) (lf 1153022670682914852) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 837765197128482862) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424494424216) (lf 837765194242801710) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900403601495359512) (lf 1022438072430329888) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139104127525053) (lf 1153043564893814872) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2617548835) (lf 113258623877198) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 9150512904345811009594) (lf 13758931139) (lf 13758931139)) (node (lf 1153043565163249872) (lf 17181728956) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3293463)))) (node (node (node (node (lf 548875) (lf 3211559) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1117010364392734806) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 9372080998813587701818) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1044959921408114758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 810743593928343580) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1135043453861691482) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958095) (lf 8117459183229922230286) (lf 1958095) (lf 1958095))) (node (node (lf 1812127763) (lf 102263641554972) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 1144050653250650140) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482309) (lf 1044959918052671508) (lf 16443482309) (lf 16443482309)) (node (lf 8523817079) (lf 1153025970023153712) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129505521691) (lf 98964972716084) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916332548268) (lf 95664357457966) (lf 103916332548268) (lf 103916332548268)) (node (lf 104576584825607806998102042) (lf 1022418281623388198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067261))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 136348368306266) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1135019264605634636) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 140752723869788) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 3408231) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 98962757812252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 1022408384273760268) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248690353) (lf 7231979442191768993812) (lf 17248690353) (lf 17248690353))) (node (node (lf 10268876947) (lf 9060532252) (lf 10268876947) (lf 10268876947)) (node (lf 16577454265) (lf 9371864818334892130348) (lf 16577454265) (lf 16577454265)) (node (lf 52232641470535) (lf 1044959918186889238) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466033208) (lf 1153029269094957112) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112087) (lf 102263641915450) (lf 12819112087) (lf 12819112087)) (node (lf 1564847) (lf 7896134304032744914996) (lf 1564847) (lf 1564847)) (node (lf 1576329145188302926) (lf 1022431476434206768) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3383707))) (node (node (node (lf 1171591) (lf 3391811) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 139646433263623) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 113256409284686) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 846766899294666764) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 112156226453532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 1022399588314824718) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 855787294031331360) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 918828890909671468) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 1144008871808630828) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 1044959918455324698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 7674728344649111994430) (lf 1007707) (lf 1007707))) (node (node (lf 999887088542466190) (lf 112159246565452) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 97322144410151951708749891) (lf 1116991671688265780) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14966988961) (lf 1044959920468590648) (lf 14966988961) (lf 14966988961)) (lf 3293455))) (node (node (node (lf 1187975) (lf 3490127) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1144052852273938437) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1144031961552732246) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 1153002877996924942) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 1117010363385823260) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 140754333843470) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 7969849213937586257956) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 963865986695086126) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909018) (lf 7896125293534955274286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885015) (lf 140754333990944) (lf 16711885015) (lf 16711885015)) (lf 9335178535360133824700)) (node (node (lf 1351717) (lf 1117005966212005966) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 963872581684478010) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153043564894748832) (lf 1022438074443595838) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3244315)))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1135024762902249558) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 927853680270098508) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 1022438075651555408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5033385995) (lf 3342685) (lf 5033385995) (lf 5033385995)) (node (lf 8707709976289488486540) (lf 963865983540641820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 139646433280100) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 1153040261392826382) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 113254932381701) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 9297942734051098345516) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691524) (lf 1022405086409916438) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800663) (lf 1153029268558086192) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 1116991672560844852) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150149804) (lf 95664357539886) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718605853) (lf 1022431475763118118) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873))) (node (node (node (lf 172037) (lf 3359035) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 139646903238746) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 1144026463994675276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 140754334498910) (lf 892971) (lf 892971))) (node (node (lf 81000834017453136196747268) (lf 3228009) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015240155303) (lf 1144013269854748700) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297806) (lf 855760901658624012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153052362329948336) (lf 8117459187627968741398) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1237015) (lf 136348502523932) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 9371873825534146887724) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215052822) (lf 1022407285701640218) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 1153049060304551992) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966841505) (lf 1144016568389681157) (lf 14966841505) (lf 14966841505)) (node (lf 4228325409) (lf 9298086853637220974644) (lf 4228325409) (lf 4228325409)) (node (lf 17114587343) (lf 1044959919931719728) (lf 17114587343) (lf 17114587343)) (lf 3260681))) (node (node (node (lf 139271) (lf 3260741) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 138546787434501) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 1144027563506221134) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 1153022669072302092) (lf 1958059) (lf 1958059))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 1135019264605519900) (lf 3288719405) (lf 3288719405)) (node (lf 1712335) (lf 1022408384407977998) (lf 1712335) (lf 1712335)) (node (lf 2007267) (lf 1153025968949411872) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 94567060504620) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 9372080991117006307372) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 1022418281220735008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 8191246189211708604484) (lf 2056379) (lf 2056379))) (node (node (lf 999903581216882830) (lf 1135019264605519877) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14161600707) (lf 9372080995515052818484) (lf 14161600707) (lf 14161600707)) (node (lf 14832836769) (lf 124807321976894) (lf 14832836769) (lf 14832836769)) (lf 3227925))) (node (node (node (lf 1187973) (lf 3260753) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292772) (lf 783720896249823260) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 1135024762163871830) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941677) (lf 7969741115451901263886) (lf 1941677) (lf 1941677))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 1482931) (lf 6845841436) (lf 1482931) (lf 1482931)) (node (lf 1728659) (lf 1022407285298987028) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 1153018272770555942) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029725442067) (lf 95666437914670) (lf 50029725442067) (lf 50029725442067)) (node (lf 105016045559963) (lf 9371864819434403758126) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 124807187562532) (lf 1777865) (lf 1777865)) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 1144027563976278094) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 102261293006906) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1022425980218163268) (lf 811075) (lf 811075)) (lf 3522845)))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 1144031962157006934) (lf 11745419427) (lf 11745419427)) (node (lf 7047094345) (lf 963882476483821644) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 140754334384208) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3342687) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 1116988373152940060) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 1144052852273938534) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248936113) (lf 7010501419716539875348) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161240211) (lf 6040027143) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 810742497637990444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269451923604) (lf 1022418280549646358) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2040055) (lf 1153042462697816112) (lf 2040055) (lf 2040055))) (node (node (lf 10478164982626875817996) (lf 1135006071204577332) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8523341871) (lf 1144009971320274990) (lf 8523341871) (lf 8523341871)) (node (lf 2072797) (lf 1044959919260631078) (lf 2072797) (lf 2072797)) (lf 3162371))) (node (node (node (lf 1220741) (lf 3506491) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 9060532324) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 9372062994310682837068) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 7231763265011608305676) (lf 811083) (lf 811083))) (node (node (lf 774698310208405636) (lf 3457387) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221903) (lf 102260621656092) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523156041) (lf 1022431474018287628) (lf 44535523156041) (lf 44535523156041)) (node (lf 958563) (lf 6493992592248802672672) (lf 958563) (lf 958563))) (node (node (lf 1253527) (lf 138547525812252) (lf 1253527) (lf 1253527)) (node (lf 16577257623) (lf 9298122878036193493036) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881991) (lf 124807187480602) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445854497302812360888) (lf 140750240579646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12819062927) (lf 927853682484691020) (lf 12819062927) (lf 12819062927)) (node (lf 175926021652528) (lf 9150548929844295155764) (lf 175926021652528) (lf 175926021652528)) (node (lf 17114587343) (lf 124807187726392) (lf 17114587343) (lf 17114587343)) (lf 3195149))) (node (node (node (lf 139269) (lf 3211591) (lf 139269) (lf 139269)) (node (lf 11611234467) (lf 139646903238758) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1144027563506319438) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 7231979437793722482700) (lf 2056363) (lf 2056363))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 113256409186332) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1022424877082640398) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 1153012775078117412) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 9371756733043346669614) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882073) (lf 882793496149786656) (lf 66526426882073) (lf 66526426882073)) (node (lf 1711436586065756252) (lf 1153035867104346182) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1297054836503805968) (lf 963883575726948357) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953832472922519257092) (lf 9298077849736501100602) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17248755921) (lf 124809066807384) (lf 17248755921) (lf 17248755921)) (lf 3162391))) (node (node (node (lf 1253521) (lf 3211609) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 927836086473162780) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 9372081014206750490710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8191147080333092323342) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 9060532229) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 6845923356) (lf 1532083) (lf 1532083)) (node (lf 14564352149) (lf 124807187431444) (lf 14564352149) (lf 14564352149)) (node (lf 7852564533) (lf 1153025969352065062) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404368996933625331722) (lf 1135002771930857477) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224227824150620029082) (lf 9298086850338686091310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 1022431475628900388) (lf 16711884953) (lf 16711884953)) (lf 14093884496544365527102)) (node (node (lf 95119098552483) (lf 117653784674311) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393167559) (lf 1144016568389943354) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930162274341) (lf 1022439174357893188) (lf 59930162274341) (lf 59930162274341)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p34807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4a5eec7572146201435688b50e7638a470f82d30c520d3432e8727199637d45ee859d090942e685c87b4a17f10740ac856b099642f644090b9919e21d2718c2e701152f760768035083a0fac1e88e13009a2f7422e8e310a22344c0aa87b780d61edc46290b7910615aa5eec7550eae2f726facccb1c3e1d5432e87570906381422d8bdd98662f7461b839d215a40ca45ace1f0cba010c01e84831c0a332c22d89c8900b1d5436e86530daa1c9c35986b10e7a091c083843102de42c471d90b704de0b7c14382831996362c01a82312172189c45a88df100a07ec0f38da306563f3c6fa90bb873e25da85cc4150836384c70280550086022a85bc757072942d632f86531f9e022c859c04f05a1201e4678806a1632934528808aa15f03ec04550ad9eea0efa855c8f7211e420a854c16f0115429e2b78552911f1c5c2d384ed0b12223c450883f11f20dc431e8780a14b16a462550a3850e0e52850c2df213f1a44166509d829a056c29a509b86e2424c2c74521845a07e228cc5190db2148284cc3d707a2145a84bc66f0ec142561838305088d0eae3aa86950755424e420884d11213fb63a98fec90f7235c43d486f914221ba848c84d1081423e46388b29fe719147f9883ca11b0b5c157508b91de20dc3bdc74d0ef61b241b650899f662382843c7570ed61b6c1be4ff78bea3fda842c7150d021de2841c3f50c1d405e7df9016a103091c1b3507f899e12d283ec2d7078541ee221847ea0f310bc04550778ff21fae46e87eaa0eb3f94035507391e61de2419c89d106541c62768534a0af15b482b47af8f5e2052837c6750d6141b67f78778a0d722fc32250698d1a1e0a833c7210f0541963a587170ef91ea63d488e2a0c70bfc8014fef8b2e1d3c47788f30f5e1ea447088891fde18d43b0501b84ca406a830c173209540363a7843d0cda403282fc2650cc541762238662a0b7036c25b5039a07221ea82cc2611fe1415e2798552a0ab23c444350178e9e162c2c4863b202d1dfe3a6877ea0a71a1c3bf505191c62394423504f8d1e3f427dfc74b11de23cc3d787a911c222247df4f898eae3e22826c26b030e404e1d290129fe31d5c17f8ff0a0971d5c17f83a506fd412627a84f70061411e0a281d0a08b3fa440e504381aa0ba2820c24905d140fe3ab83a70f1540f639281450695155e0a285518aae1b842a8503b8d1e198a81cc8d711e940de225844900611d6e3a6875b206b4004819c74d0e2a1a043bd46138bea184a818c443201d0eae1d58784a05f0ec43c2502d8bf60882815cf7d0ef122ee3d788bb0c8940a63b190278c8a238447888ba9fab19dc7ea829305be08823d5c7ab111d406e17f81730eae406a812c66d0b26408e2d4874d20421d6c47087af110e23bc7cf50218b5210fc343874d0d7a1b043bc8faf0b0d407e4728888888f111c22280309f5f3ebc444501d81520f6408f8030a0370ea41c250199ff623d280bc6c70ef140562fc85fb0061404e3ab82ff0709404638b85ab0ef121a646388688f431e843e380cca01f19f47e8500d91e61ea444488ef0f5e23842c9875b0d82161a805c74d0ef5402676b8eb1032e3992803c0db200b09941d482cca0071c940a28344a0033fa44774fff8f5e23843ae4ffd8dde15627f3c74d1fcd3fee46b88b09ff3095c1564ff787ea184a7f3c24f073e0b5c3c08fe705593fd6322888d1fe7231c45f4ff1874a0df27d4cfa90f013fbe3a785970b0e1b043af47798e9a1de27f6c59f0e0e1da27f5c8871fd323c44704823918e208a7f3c823118e23da7f2c8c50f6d3f8e1e884049fc3010411c81eb041102fe01e8287017d060e3ea818191be1fea08cc1830016060208bc119022e1bc27efc2f906f93f7634880c5017e19d404f82670cc5150601f82f7060604d229dc53b0a821bc27edc03f02ce022a7ecc1eb040d3f5e02a83d50886100a7eac23b04720a4a7e9cd610822358a255c4ab1eda102420384a107a211fa7b6c423084a11fa255c4ab1ed93f463ab82610cc53afe11a82311d7d3f3e029823d01153f3608a81349f9704540b381349f930154214808a9f8f0a347e2c03d017d3f0e46f880490bb237442e44dd89ba022a7e0c74b106e20fc3d787ab11c2223c7dfc5890b161b0431a87629f7b03fc0604fbb8866022a7dcc6310ec6232647087af106e23241b686410da118c631886371f6f1b441b688cb11ae20ea7dac69709753ece47888369f6306e41a54faf8f5223ca7d6c14503ad3eae0578e649f1b19c47c64fa99f260dc27c3c5f30dfe19ac7c34fa7828a154a7d2c2f906493e8e3f188cf0f953e8639286f09f3f1d34343843f0ef21b1c2c34f9d873a3e2a7cdc25306e1212e47d83c30f5b1eb44254f9985fe1bc27cbc7610c6e0db27cac6fd0cde1d727c7c75705fe0df241cc74d1f1e1ebc4708f8510721ea4479877d0efe1af4317875c9f0b0dbc3618f849f2723cc7c8c8e510713e3e3a6883711de0dbc364877c9f1b02bc13d4f8b85da0db27c4c2ff04ca0df27c3c1f70c153e161b886370eb93e0e3a6888711121ebc3d488e111e61d6c31787789f031f1c46e88709eff1d34344824f0ef63df632288f311ca22f27bdc6f50cda1d727bcc6f906a21cba7bbc2d70d120e7c1df877b1eeb21147b9c8f111dd3dc6383876e9edf02bc0cf4f6d87aa102a7b5c7230f15) (ReplayFast.packedGroup 6 0x3a486250eb930217cc03b803d002e01b402190f1103a23c445186030cd22764241844321d543c634282af04ae26cc1d28342a1df15a44c090f910d62964342861514921ab487890ef21ed43e61cf8e370e3629c287bc5f321ea257c33582d7049e180c15788a311e2207287ac03f007a010414a824d04c226cc3a8836d05d60bb44ce90f386ba0c8a877c5f300ee005c036804321dd43c643586ad130218540218a490be601dc01e801700da01042b486d30e0a38dc4ce81f712be0a54126826113661d44176836d21df20dc47888a30c0619a44ec84cf21d7037474650e5844a367a869d0e500d521ae381886aa1a30ad415e8384a18b01ac87280b8a1730c341de4f378082010c7794e4b8d22392613283a305a1391e03b807b05d1362e01e80411b1538de1cc839f14e238a634687849c3f00f402086b31c27195c14a4dd5807e00f40218e490bfa391a6c5c0e301c2392a6b7cf371dce17f47974d3387320d341d383b106ba26cc4c0899d0ea2095c17683bd06da344e7d9884499971a3c26b86b0855b093c1564a5b8e3a26be2b8873c910315e439e486b8af21c7c39e48058e9a093413089b307421e0417688f31f220db2400c8b111ae21aa373c2ff068515a637385688f7f15bc2a746e7807e010c37386d50e911ed646388a88f4300fc02187498af21472374c0470f41033602380cc8dbb1a043074653919e1ed4035457f90f2077c42188008aeb132485c806a8ad315a436a86dd218a26bc31586530afe1adc40287bf14b643b430a87490dd2387c6b788810e76332c045857502c605a46898e371c26104486880371a6601246ea81571c3e03c432986b721a609bc16f8e2903ca43ac6c5822f061a22d603588b503f143ae37486dd1fc20d1a868c6fb0cce17cc19181ef0c0a1d747dec8a711ae239a71bc6e90eae1b54203802f1c520b7c103832321a138a637486dd04420d1a665c2e70eae0e546f548819c3e1b5436e90ed1ade03c43938e29083a05642648875119e22042b545698daa1b7486289af0c56194c2bf86b714b643b4393848b1c3e35bc0788e370e8238a40ac8569081243ac07c8da28ad3387c714841d09161b9c36e85230ad2220446788750996332c875855501f238160b0808a9997113c2028fe30052381422d8fbd199538de70f90ef0aea022c07c8cef21d6124429f8e36a1df122c20490eb01f2432a15bc2b7044143b686490c70e8143a643e87df91ba1f7a865c5830115431e0b590c694b7194c32e804f00aa12d452d873b219643a4875ce1f1c26123c67750e98dce014402a86dd0aaa2794714852d1c25432e0288d328cbf123c29689e48aff26bc86284e90dba1b542bf87410d5a18ac32f8da386c2022a4b9c1df21961f8a32fce291b7a1b9c36e865f0ca60144027805300aa34cc6778da30596384c2aa82a30a5a25ca43fc87f0fab237c3ea50e7883215aa872d0cd0f6515fe274873b0c5615fa6bcc531092a27922bfc57f0116296e02980510dba1ba41a3499f821604ea3dfc9af0c56431437486dd0ca61b546bc86b7133e1d0471d8a5a830306043df4a5b8b0643724cfc6531af21adc4d7862b218a197c4cf839914b60d8404580fb059a1d543ab90e5181e0e7c5b550e5873a0e6c5d24a5b87321ba436e89b580a2014c1a5499f935e18ac40290c5136a0d844cf49b58ca635e427486b6933f1cec2f987550e921b9c36e875701163f240288a3514ea26d452d85550d021c5450b85a709da0d743c0899f11ea0bb4871c6ff21c3235c86fc8cb0da14376274808aa1b71f2c86cc8cf1101435e3fc87c791ba1f1a86ac8812197233c3fe50a5a196429463650cb8b4e16ac62a4d79935e201486286dd0daa15e43a083611af142d638a86810aaa154c2d183ed0f02406430750ab8b4617ba6bcc62b0dba1b543a08d790d5a18542f987490dce197432990d505c642d40458fc907320af40288a5b0aaa12d43408715219642ac50b50d58c561b7436a87411af20d7435686150be61d2437386dd0cba194c3ab90d501163f24028804f136a296c4c1899f0aaa12d43408715073e095c1768a1713ea0db4841908f1079435617390d38eae43461c88dea9af31d543ab8a7506c2022c1738b5706ba0e441068bd703ee35e2855c781215627d2867c873219b237c3df50cb8b46432c2d385a9142e312c04580f9096d432e2d18a3518da022c2d580f9096e3152864c16d218f040c04550a387320d0a71dc05100a60d1a4d7c805218a1b7432986d50d661ac439f90a3048e041c4d78e3b01163f3c02a90c714b526be4d78e3b8082010c71d8d8b0bfa38124d7c1070daa1b7439f824705a6428c0458fcf0dba015437d86670daa1cfc1a687550e921d5c86389af14c60e741df90510eb9431e71d8da30c1a384a862c6dd0ca61b5431486b1218710c439e50c1820a022a402c8051bd5428e36e86d50e7a05bc39f4805900a1b7436a85790e8137d62bf874097bb169c2d48c44916b3f0c3d94805900a18a43ab8bdd1bea36f435688b506ba0e4417382831b1608946d183611f9d37d6113822d1b46362c18b8fe097bb201439d86290ca61d5c3938bdd0d6e428c6b78df50bb61b9c36a851aa14736f40778e2902b2194c35b87571bea344c01b86e70daa14740218e2909c20fac1e88e13009a104c3db4fe580d63f944414df58632)) (q (ReplayFast.packedGroup 6 0x1041d289b30ea2095c176836d106e23c4451882b0c0a0c3c334834d13b217fc38f804310d600f435684890e06175c3a043bd949229642b4898121f218044ce81f712be1a6403d806d00360884249803d00821c7c34d89b3077a1d4412b82ed052a0db432b88410f0a213453888fb20651a6e17f8261069606941c24699949226740fb895f007a01041d283bd0bff0e4c14d43bd8ad2260487c89b30ea2095c4ce82ed06da20f446388bf106e23c44228043149207dc4af86ff10d62964342849303b218542f9803d05a61a6c35683bd069a1c0c75785ff0d3122ce74f8ec3032e3942458c30f105f22a4463882e892722c4249852f0d2221ac52c8a49002e00742b4881705a61adc45982650746198c166849f09c21132459c041116639b41c88ee891671c1439983911d820eec772481792be19ac30a85f3116639b44ce86ff0c0a229c46b881704ee093412989b311970bfc1d188bd872e0df2459c71f0cd618542f986db0de61ccc30288a3114e23c446b88ad102e09dc31e825313660eac1d18a7106861c5410786109163124c424c52f12be29240fb881c903f0e54192452f807a010416f825d0529124e40e8a4910d618544c08493104a257c37f856921f201042978703103e3b8c1dd8ec4904b1bfc2f9866b05ae093c30282771043229c46b8816903f00f4020829521ea098441b89b311e20bb4415830e8a5f010c52486ff061215a44c090f9092601ec036886b0036088452c85f300ee00f402082d30d5a0ba41378703103e362c79b852f0cd2276424186610532208445882ff0725208638f80410e4e1cec7a78ec31dde42fc776481f8e3e1bfc4c086850be6240c01f803d0066010441288b10e76207c7a78edd1d3e3b0c7288eef1dda08440a8819701d2106422d90c4903f260402080431e9e3baa40ec99d0c031c1473642ad85ae0ab2249c81f1492207430085ff007a01043818e6d133a07dc4af84930a5e22f2402c6570d6d14be38184930ad2260487c886b14b21a1403d806d003608840218a490be600f434d852f11620bac17f89b30ea2095c1b6883d118e22fc34cc6450872120c33189d904fe11542288e5a8a5f39b44ce871f14b217cc01f80430e7614bc34c86ef0a391a663c28a7100f601b400d82210696296438a874d13021a1434c90ab10091a663318439104226cc12b82ed1fe60db2297ce6d133a1c7c4c085f31e9d124e736899d0e3e031c2b4898121f221ac52c868500f601b400d82210c2a29242f9803d00821a6435690f5052a20f441d824d0cc2098446388d7136622cc45f88cb0ea2191429788b110921e145388715100a1b742d1849307da12ec4f948498dde260419b8d328a5f39b44ce826113660bb43a8871f130243e452c86850c2a1cec424878514e21c5440286dd0da2168c29783ed09d6153c50948499e9e260240fc703149200f40208e6d133a07dc4af8849103e22f670986b6903f2124524881d0e0618042ff8569130243e44358a590d0a01ec036801b044217cc169869b104a207c458ce6d133a1c7c76c8342904b0bac17f89b30ea2095c1b682af104620f240fce6d133a1c7c4c08a590c2a17cc036801d00fa1cec7a7878514e21d3441286ef06520bfc85a89b31426101c12b881e904b1e14538807b00da006c110898114b2007403e834b207a284c203881f049a095c4d98821870a06f42f7481f8e2a1d3434282af1042207c41288d711ca213445888bd11f6420c322878113e610e42d184b0909329243818e6d133a07dc4af886b007a01043568295053609844244d33849a1a141d98e8b14e21b1c40286dd0b4614bc1f68559142521267368392903b15a44c090f900f601b4435801b044229640218a49003a01f440e8e7d1c7e212435b8f010d1e0a8c4f984051e26123c7884849930201dc03d82d305d239b442486ff1339212613786150be600fc021871f1cda26740fa8eaf1cbe3a746af8ed31a6642e4185832714e22124378871511ae13ac86f4eaf9cda267438f803f00863d5c757830d1e513d5e4ce85f3007a01040218ed905d60bfc4d9875104ae0db441b88f11146180c33489d9090619847a8c3930531397e736899d0e3e240c39d8e5f1e9f0c9c76cc6f109d63b6272fc0e3007e00f401980431e9e3abc72f8f5102a2065c04780b1083a434a76cc3a51d16095c4d94e8b874a0ecc4d98a710ea20bb438a8fb69c7f39f45248e6d133a1bfc4c08a4903ee38fc4af4e7d818e01ec036886b003608844c08a490da61b6c37987050e6626740fb895f06860d1c71f8e8b0d1e39f2745ca5900da0074021807d13e610140a283b30392284c53885ab07ea3d5a73ec06d003a01f40a281c9080e12e271fc56921f221ac30a8a490be600f402086ad052a093413089b30ea20bb41b6883711e2228c301866909c2276240ec569130243e4435804314921c0c736899d0dfe07d40fb90ef1cfa0b4c34d8ed90e0617cc30a8a59130201ec036801b044239b44ce86ff0e3e1a1400b801d1c7e113c3348603114623c440e82af049a095c33189b305fe43ac39d85ef0b721132736c03f008239b273ec98100ee00f400b806d0082010c35b86570d1e0a5406e895f05ae39f2736c2f721e538fe52c890300ee00fc01e8033002e01b400e804300fa2764241844313e6101406e8e8b1cda38fc1f88151032e) (ReplayFast.packedGroup 6 0x9da74ec2ff074a40f2745c74f0e9a324a744c0550aa139f62fd865b04120a5264ac5f30bea32526fac7031be9136e17384da9cdb1c5438b8c769cbf16d47d34e5b9d120a8c77f4d5f86c2357a728c71d0e0615bc3a047498d121a045ce47478e061d223a2c7450da61d1a71fc5f10b02432a71bc16302c21d02709c5830bdd362e3478443096d357e1af808a9a671c7c315835f0e7d26b62f881ab0bcd25e634784cf0d6d240e381857d0e79136e34784db0d6d23be38f8361027e0d1226ac68f0c52135435848258e962092471c25711670e8445948cb869a0c3a459c689110f1d2c4434837807e010c45947af8f5e20da45ec5f3114620ac302830f0c2a0d3439f475d8df6199c1dec74b0eb90eae38d8e288067232c0198601132100ce1de874b0cce1bec3ae88e111e2180447788bd006614bc1d588cb13120e441ce89031e7d22f601988cb0ad2180434889a10e3640ba1d5c601077a15a401988cb0756238c132874b13221bec333875d11c223c4477852f12060bfc45e4903873240cc4ca48e38c0226821d5c71b0755232e1de8309006614bc2b488cb072214bc348871f205e238c4818a4d135624b61ce8f3e920701044818ee91e7e07dc1ce894c9033231c40c48e38dfa14bc1cc88e30dfa010433389030d423ba40fb895892070104481896091c729344968954919700cc13283090a5e15a446548b38af21462435c03d0086138424447a1807e010c2c8851e806700cc37586d70f4109b60c88d3480670ef42b4803304d9212634786b284db18044ca826d0c0225941cf89910ebf1bec33386a084db1c7c300826d13411a6e34784d7097118967ba83c088a31d2c3af434f84ae3e2a019c3bd0e9600cc1a7862508a225dc4d58d01116511460ec83bd0cce114437e874b007a01046808d330eba238447188f111ca20dc42383c305a60a541268f8b135918961a78033077a1bf42b4862508a225dc4aa8a3d073e19bc35044518cce21ac0fb830900820e5c774434f8ad21c7c0198451149a15a4019871f069e114683481b71c5109fe13f8662869f0ef42b48033069e199c37e874b130a26e412b82ed073621221a7c71f00ee010403d834f130a189417484508c4b1c7c036801b00f60e94110869a80671c7c1de874b0ad200cc4bb826d149a0e7c4598625135524b633786a1147922ce12b82ed06da210442688fb206628f2312c03f007a24941d2900884db0ecc71440338e3e0ef437e830900ee01ec2b4866700660ba431283911166199c2f9804104da240e0fb8ee884db006c00b826d0e9625844a6894912b21a3412b82ed07361a14331836d08723fca312c07700f60ba433386fd069e1894459c86b03ee22ca45bc68f09ae1ada459c0411d8a3b8c16b83b911531a844bc486b8dfa25244ac839f0d41189603b807b05d201044c2845192c20b5c0fb8ee2869f0e9c7144033877a15a4393845110d622cc680826f0cce17cc37e874b007e00f40198041008634cc7628ef31d42394c3ae815101d2065c47488e3118e239445488470c0a185420d8e1f05a60efc1a78625116e22e4467889d0f821ee4058800500d522ce2b483bd08a221ac38f89031c5226144dc839b1165240e1cc8569077a1144435871f076622ce33385f30dfa1d2c4c289b904ae0bb41b6883711e2228c4158605061e18541a6890290d71c7c13083a510d600fc01e80411d8a3bc47508e53073e065c482486b85fe0e14714806d0036010403d8985128621ac110834b037239d41548ede90d700fc01e8041116511461de856910d61142436c4ed0b4e1622228c45110d9221e3ae8fe9211521b638f8e29007e00f452f8979125a0e7c8044699918e21b2228c71f1c52199c37e88871a6626144dc86990736387c30a84509a671a84680c39f073a259a34cc6670be61d2c021898513720e6c34c845104fe17f479c488780f601b400d82210cce0bfc1308385110e0bfc03d806d003608843a587150d021a843ae839f11c223c481e88ef12de25d445fc5a70ef1221e0b982ff0cce1d2c4a1903d143628dc27685970ec6238447888870b1216342d28439209e27da435c3bd0cce1bf43a5839910d625e41d288bf135921ae435861507320ef433386fd0d420e941d984518cce17cc37e874b007a010c4dc8451130a095c176836d087220dc47888a311c2180c3b1859108a6121c4ee49038e061cfa45fc25705da21261b688259ffe20da40bc8ed0f5a0efa350c74b206a1d7234cc03d0086114421c86630d1e1a844fb848308762772228c9b9130a095c176836d0d0a3fca1dec3bd14921144297895f0dae0104736899d03ee0e5c6bb4451877a1b7c4358a590c2a2924036801b00f615a44c082211c6e18044ce845112be124e0fb882488a3260434286df0cb2196c30a803d0082010c14a86ad0906276422889b309260e9434d449392760e9401f803d1a0232e40cb8d5a88a319a437f85f30ea2095c176836d106e20f447888c7114622fc301864508aa114465f43bd94920ef4297869110d629642b48493103a257c33586150be61bfc30288a30e3e40bc40b88f114e20b4c41b88ad11de1d3438a86810c22083c34c82c9049a09947ce89b28d330e6481945ff85da0c3a249c849077b260424980410ad243e41de8ef1149221ac30a89810be615a487c8601133a20944af86ff007a))) (q (q (ReplayFast.packedGroup 6 0x401c8a1c89711e912ae2e285b1095545060f381f8850b0a14103513f8cce19bc59d4fa18eae0bfc7d0513d85fe44aa89dd00108a144e607e80c4a26f1f543f0513581ea0312899c6890f0144c61189074a25f1bd4228512d8f861f62895c3a304ca0e12894c43d08cd449e387877ca24b19ec1c5876aa24703b426590cf0169448633687608f0b1c8c1d38784a23f0e243b5511d8e16445638f9114a1f71c3c87d511b8e161bc288cc1f70dfe1812460c7230d2a230288bc71121c144561ae8740a227097414b511184ba0b32887c25d0cc5220638d8880a21b10fc345849aa21740dc33150fb8ec61e26800877c8f0f1e1c3c486e321f5442637e9104a20f026401851058cde1d8a447c17b111d440e37e8762a2030be41bf4fbf9f7e1df27c2c68b1f0943fe37e8450a1fb225c39750fb8cae0df287cc08307d543de1f58518a1eb0e243b750f38d2e198a878c26106f943be17c86f0a1d71c3c37a90bea1bf199c37d8762a1a3098478050cb84d209ac82450c7813a3f12862c66f077942fe7c185870c6a18ec3b190010ef142e64268874a16b3dcc2c3863b0ef142ae80083bca14303ec166509b87a2100a84bc3bd21120dba845c4f30a2d420e1f58516a0d7045c18a8134a0d3407c2c3506787be216c0355053884e10a439e504f8b3a11fa81ac87711a140be1a6831ea05b1c0c2be8740a0531ea4469501188763e52804c4d90bdd401e37b86170e593ffe3d9881304253fce299887b11153fa60b381349fcf09941be4f69822e04d279acf351ed13f8e40683de9fbf16742f84fdd8fbe1e9a7ecc4cd088612c27eac71b0f053f3633687629f973fac2284fa984ae3ea27dcc6f51f6f19b42c98f9b1fd61d8a7d4c7631f4f42241b84f9f8d3222327cec6790b421da27cdc4ed0b263e5e21e85868b6f16dc3c14f958e96095c8144f8b887e161a1bac25706e93e16127889c896719542594f359e6a1ca47b34f7787a2101a772c6170e5522f637f88bc9d8701347724e5f806a43124cfc751213523c63a58fb891cb1d2c7cb488f8ea2223a46fc0531fa918ce01e8fdc8c6318cc31848dd8e963e1246bc74d1eed235607890be919f1c6484148cd8d123f9a255c0550955231e2d48f9e918b17d476148c38e4a397a460c755205d22e63ab90d0869f1d441a748ad8092267a36ec5f50db90ade02982b6914f091c863486d8e9a21b2452c7511f35148601c852091431d2c84b43718ea20dc2301c5f30c05049e01b81268c1f17d430741fb807207ea0fec03903f907e601c81f887c300ec1f043df80760f7a1f1c03b07c502d601a80b4816f00d405b40b1806a02c2059c035016502e601a80b88277012409d413d809204f209cc049027104ae01b812a8197011c06540cf808e033a069c04701a5034602380d0842b012c10a42178096085a109c04b042504b601b812c87cb00ec1f2421980960862094c03702510fe602683f887f701341fd43f7809a0fda1fec04d07f91df63a6877c8c2317d430843cf91ca0f3a3f9c8e50fe5227e47288a490ef23c445647a5918a1e9242bc8c510ad202646288088f8723143e147cd918a1f32431c8c510ed2186462886285eb233c17a4855919e2152408c8cf10211f8e46787e28faf233c3eb484d919e218240dc84d10351fde42687f68feb22843fa489d918e41aa44bc8d711a920b646b882c910b235c45348439086227a43cc843112d216e421885a90cf210c4424853908621e2427c84310cd20a644e88b8904f22744134813913a204a405c89d10151e8e46f87a2901b237c42947ed91be1fb23cfc8dd0f3d1eee46e880c8da323343684645918619123dcc8c10c890f3e42783ce85eb20a417a406b8f7601aa3d9c7b900d51ec63d9806a8f4f1ec403540158f4e00523d2c7a500291e8e3d180149ef70e84344874d02f6095c7d448419082213447d8780911323cc47288890b1d3dc63a6905286db1d441b643758ea20dd21b7c75106dd0dce3a883728ec71d2c3b147618e961d827b5c74b1ef51e063a687808b171d3c2c5458f8e9e163a2c3c74f0b0d16263a785888b1b1d3c2c646058be61812304c5f30c11181e2f986068c1717cc3054ec180aa3b0226dc67709b50eae3aa83aa9c531d547144d8b899e362a4bcc67512f121ae33a886a8ad31d4c2b44f5784ba42827a7c75520d13ce63aa9066817f03fc05f4f378ea63dc2794c0551fc53c4e34b90069e231a1c8084f018eae3f7a11cc2391fb13bfe01f8fca9de700fc7e6422180a60882203c055080d102e02a840a880b0154202440380aa100a204c05508111e1e3aa87868f0b1d543c247898eaa1e223c1c7550f051e2e3aa878a9de31d547b542078082081a1c2c75707091db63a9876c818700f406140c1807a03020f6c5fb03d90f6e2fc83da826b00fc09a40dd809e0372062c03d018908160208204841b0104106420980820822105c04104150fae02183ea86fb1d5c1be437f8eae0dfa1c0c75707010e0e3ab83829ddf1d2c7ca476f8ea61dba3b5c7530ed51da63a987689d171d2c745452f8cee14ba776c05320591e7e3cf80149dd721d42654ee5882215d2052c0a50cc53b7e20385f907ae1bc276ec6f102423b4a76cc65b04d609a437884fb89f213ec0184ed38cb6196405590149d871a043084ec187aa1012757c6d70dbe1cf274fc66b03ee) (ReplayFast.packedGroup 6 0x139633a84e501fa1212106d1f51546479c550853b152e1c5c10691e3120a241c17f83a5153213b42d38fb7217e2a4c2c8867509c22a6c54e838504c209ac8da8fc503c603d40e94a9da3c614ec54b85a71f6e2a4c33a871709da2414483875702e606140c3837b202a2a7421c84430b1e487454a4a9da3c6198c33f922495370dfc1be8185030e1984134803107ce11fa53bc173115f13b42c746b9a1fa23d229dc53b15262a6c54c453ba3ce2a848fd91e71542478c4578a77152a083434784d7088612c429d8aa3153a1a0435c879d153e1c3c90491ec953714ec55186b90f3a2a7c38791e7154208348f1866d0b261d8c47488e7211e225c54e868123f247c42ad81451d3a481c2a846b994ee2a548f38aa1041a2a6c549866d0d722a7254dc4d70d1e241433a84431b1625e466584b1049203e42b98fc88d7314ec5518715153229dc54a84d70d1e479c550820d23c62a4c2c9876311d223b484787ad153607648fc83c71d3a0b4c10786b90c2a231254dc56d0bdd2a3e125816b236129de29d8aa323ce2a84901921b241d1c868e488d08a7708343468721207d0836913820d0e1614ec5508673223d14ee29d8a77153514ee90c8a9724462a8c29d922d153d29de9118aa30a762a7c106870b0e1e0be48f188f30f5229dc8178a9c8a77083491387050a76445253bc20d071247cc550453ba43215bc54b420d951e489c9118aa324322a5c2d191e30eae48bc54f871d1536449453b81f70cd648cc5508701153a421447b8f730f6a22f430282eb0c2a1cf4699853b041a3622919c5a31dde23847b9920ea24b2a74913922f153e449455092231546168c84288f324631ea43ae51258e024492917d1e71542486c9118aa324322a5c916c70f0b461de434385bd152940be3338617205d48ae28e84790a35489e3ce9219152e488c8f39226a4531f343f85227953e2a8c38785a323c62a842d88a950d0e48968fd9204a44748642d98a96a23713cc88d5219a43216ec55152218ce61c1c3b5521f8b1e48763d588f91e21486e47987a92435486638b92190b461de447987a923ce2a8490dc75d1535486690c8aa30b7e2a543418a9ca4331a1c2dc8a948d771aec32386b8a42f19d427086b0919f17d446747858d1a1e1290acfeb0b19484e3b190290e5516de34987930b6d484643b88e0917f1c5c45f520fa10a2a72906c71f1f31482e378811705f23fa2901c5a9153122be90188aea413083c74e5207841e47b2902d0ab0ef1480e3d483bc9e6f19e42d08f36a40313cc7d051ff87ba180a7ccc7571f3147f684888fb201547e68fc91fb8cce2a6a8fcc34d23c60ef435088e107320e747b98a91210a0bfc8018a970b4e2a628fbc70b063d47d634687950f0947ce8f18387218a29da8f8d1e30e5d47be8f38aa0a3db0fb43098a9c8aaf16f42ab51eba01618f41b651e986a217fa8f3c79b0ce63fb22b9c1e10ae617ba79cc68d1e71479645d8814a287450c805500983c640228f1c6f315361bec37b86ff15422a7c54785790f3244528f0c6e109ea1cf421783eaa3bf1e6c7ce51dd8f363fb28edc39d04a645ca8ecc3f51e2216ac47b91d78d32125a8eac4f31185474e3d588eb0ec1344e68983bea3a3094c1b6478f8f1e3fb28e7c4cd20f547361f383daa05f23dc47a87b5112e181439681ef205d472e7b9900aa3933dcc3bc51c78c5600cc04551c58552084a8e1c30d03f14706009800b091e03341fb884f0fa146fe8db87a68913042c09544818c8e1954241447d89121934240446d88fa11b433151bd81e215fc2614859901621628ddc60d042946e607887fd03bd46de3ef813888e311c41f551b58c9e198424251b3832e04a28d8c73706cd209e086818b02511fa62ea85d30d6d12e642787e8896712cc25c42dd8f66209c16e51af8e463d3a8d6c6d30dc2146a887c67d221d46ae237851aa35321141e051a781261ba28d2c4150ca5468e37e83bca2d70bdc8b54ffd8e4a05147fe903ca34319ec384876e8dc711a423b8662869308bc01c8049029a41d21a0c3490dc60d028cfc52d027546760f3806100c6204c419880b042e0d5c30b81fc8a1313f428486f0a337129406e51998fc604ea08ec11d0de1465e0858128a32b04a489b88aca3270bdc3785191824e463e00580b0a31b0cd419486f0a3170ce4378512da25a04a28c4c10d032204a28c3c7cd1135461604d80c0a307023c06680b3230343343e4517f824e44dc09d4303860600c2263c4c70f951fbe087817f02761f8c3f7517d82fe1fac3de477b9ee63ecc3bd517b908e21147c88f730ef545e637686df068d45de3a89175113a20f447b877aa2eb1b143669173a01645c67c9836ca2df0904104516d8486081a8b5c71f068541e60219078a2d341d403587e5109e04ec00983f6a2cf169c87551658e16412428e51638c5e402a8b0cfbd0c05457e364836ca2bb043c09c515b82ce0c641b3515981260332263c7e3027113062608065098d455e3448257110d455620e8e1a8957133c221868f095612d48a9c1cb096145467048d990c1a38928a7c80b0f6545363d988290c4d452e214862c91b31c4437a872d11b2234c84787a90c1e18bc1de44ab899e1a3c33a84ab088612dc0d9859d0bd113ee27d8552a2931c5481990190db9451e0908030855f095c1574f7788463dda8a2c7152066)) (q (ReplayFast.packedGroup 6 0x193c3b752f3a5e611fa97fc8e90f6a182a97ec52d1e854bee07e92f981363f1297bc67504921ab483c847ea5eb1bd490252f38cfa3f1423e52f182fe1fac3e9526f821649ba8cbc149232d20ce137820a823f0d5c4198138823b047c08e52ef88ba0674976c08f25d94b5e15492d6a5db038405952c9891a4b222d6c5850b594bae0f38212a5d31b8c06052e789164562972c431011506060c080b2a5c716e420152e181264aa296fc7290ad54b7621284a508054b6e22784c2a5b311cc060525b8202496a96bc60d04310a6e0c581de85230a44327829aa5ab05440848182a2cb1fec0ef402b8a4604ea00cc025004200640159164a5a712e41fd50fda1fa158a54eca9d03bd4b460c892caa59f10a420352cd88f203028c3c0fd018116be07384910b0a03348c385aea5970244059528982a24a22964c41107ed25ce0a5897302754a3e125808a906720cc3f3526f82924a3c93752c7811e4b1607080cc866f0cdc19e86f087571e441d552c3884e100a944c10b25110cbe04c80f501810c9e19783270de14b061228fc8a577433440692baa57f130c43a887110aa1f1c1ef800f01994af627f850d23194aee22f819b07be003c05951a5809a469295cc0190042022a00bc017003e022a95bc411091a130a8c8d0cd23214ad600580b2822f04d43818116a56701341e59066a563092c31652af86323fa2413c151104d4ab618c8efe813b027404f8662a557124406652a9891e0332953c2a3019549ae01b926aa54b00dc0aa841d24d54a8e1e5860d07f14a86047845b0169449633b9124a53f03d47e244a9807a03f4045449f893e12a4331529d87360d3a8d0c6f507790e361ce82530ef50afe1c691a0856b0ad415f866284fb0434186812684eb09d431b827ca1ab077c86a8562a537079c409880b03f20b5c10952998096105430692978f66204c10b51318072053c024842122614a560a5810f12e604e243fc155025221fc2b15293844a079c0fe456f89e615bc381851ca5230524085819323294a3e89b8128a51b218483a800307ed4a2e21884a50a8a1022051c0a3056a0372944c1990307077c0c18128a50f108c257909a9f77041c7dd52858076106483a52838126032a6ebc3b71bad4a06149829901fe030293fc52d1a5d49f66d383bb1b7d02f605e9014a4f7028480a454da4a2153293cd25f1b7d49de0718ce2a4eb0d7491352738dd61b5c1ee851c976718345d95271829249be0858138a4af1b7c37681b3035a0d2a872d2571c02105c70d4d719ae243946c3526d82b20544684526ba0ea1f6409452699a7e063465a5267808200f414c526581d20244058516f8bf645ba931c0f301ca338a930c5a107d5497e67f830d1aed497607d809924b711d40604d71846208ac6b85259807600e46bd5257883e106c6fc48b583ce22d292ac0e901e232fa8c8c7d52321494e569861715a1494600f806f0181493e18d9226a49b1bac36b851c99af012c0238cd6a497026406e5249a49236dc1138d9ea49308d41158d8c8a7f109c29f52478822491683a87ff03bd490e3f2813aa48335740c58d4299e334142968cf0a47f227441e8372a47b020403f8366a477021c0448366a47306646955237829e145291ac5851a5543a609d90e90ac50ce62948338a3bb19ec8ee523381c241d2917cef300e216fa02dc15d00b506060c081dea45b092c316808706cd489e2fd8dbaa44b372c3948e2090573ecc41552239b8e370c22d8cb2a43b1bac36b8516a4330094060520f9a7a34dc1868cf2a41317f46ae52079fc245e2901c14b027547ee02680491a4947e60b091f38dbe1bac2fc85550aa6128420251f19c7247b671387291ba5472621a862ca363035425b518b8bf6452e1228208a24b0b9c35b453f8bf214fc203511f82021ada485c2a305b92426484890b011511be23790c388560faa71dc6df0dda38ea2dfc03f0b7d414e36f86ed0bf60d141a383af044140be035885b07c940b64798f9106dd3f967168d6b031e06643498d4f1a1e01c47794e9b9d36330c0cb8d0a9d3706640cd8ca49d2f373c1dd8db69d1b359c6e583bb1b651a4e716818f0d253a0e0b7808b048e090c14a4e758c521ac2738c6df0dae10cc8614e6f8dbe1b5c8294dbb84860822677cd571aa20c3467a4a9f9ada374c1dd8dba93333834711852d1a59264e16f86b2906b1bac36b851a8d27353c71681990336343c66385bf822a153604d90148a931a4c2df8ef080b3012402c8e708a2b3f942b14339883a12341fb90b909850176430888280b301640258e7b009a3a440288cef19da0cfc19c83311d0601742a285491ca23a5c7f088351cea145474d405d9d06012c73d804d1d223ddc746854d0e063f8473a88351d3614542fe8e971326143402e4835847e452a2a6c04d1d223ddc741804b1cf633bc76f8427085240b474b8fe11d363a3488a8e748a2b1c0c88a87291d1a266428a805d861a39ba02dc113026901660258e7b009a3a446778ced0e162a7c02c870b009639ec0268e9100a233bc8174059809639ec2a6804d1d2210a474d84271d2e0c2402c805d00b61ca41ab883510ce15aa88ac7290bfa291287ec857110540be19f83391dbd15361988e828a9315242a686f0953f15242a6918a953b1fec3ea812695371c1c7ce4a9381fe3f12483c30504d20df229dc1650269) (q (ReplayFast.packedGroup 6 0x1e343b453cd86a21c3c46b51778ce245da9e5cf7310294f2638793c6864b010401f8324a2ef1a1c21d9176a78f0e7c9e04fad875e3eb2179c2f305e21e7c40181f8a78b0ebc9a353c38d1e133c35a46d18e9a1b429e0c68920154efe3d490c49d4b1d9475253bd9f5e3e2a320c83b0c811b4631c86d121c24244320c8f523d518e63208638a06b185c3c990351189417602987570cea1a4489e8265043e06149d6905ca7771c3c89dc689073e44ec805505f8d22417a9dcc66f21554c96348932489f3154c2a884f90809267e0bd899e9c531c8c1d9c3b31c514e969d28384a6a3133c9a853b78cea4dda9dac4cf0886120a08ed31102394ece40d8890a76303c454ec18b15394dee33790c505ae093c9bd88e8a75f17d4341843f1139445e2fa9116a75b1b7c17f83a52026061c4da818520293b663928ed8a6e7093c16b9372a75703bc11a9244a75313342f453a7a026412c9d2c261072d4da62dc9368a7471904366836c8e0b1c7c382835d0e850e061c2838105f20e5a1f0c5fd07c14e8620f8652a6d313349b4539f87524d529cec43b11394046336868b20214e6e345889ca733198414a504782e6411a9cbc43d08c9433e86784c2a72b3ddc25853938ab61cba9c8d0d703bd060604880e9031a060254ec10d02a22a729c7c87510aa0f82131c30104c54e3610f916aa71705ec9c45003875e400a9c4c39b04ae0dc29c3d08f119d4e162fa86831139411e2da9046a70716349c0c64306e14dfe389872ca6fb0e641df411d823a06229bdc81904f13bc611e82c68c7f163431f90e085f7083c9a1420185f6097c10046958c9a198414c4291808200f414843b18d2a0ec47785379885a17a29bbc4cd088612127c4c3971f114dd61c39362a6e702bc3388278a6e319c444e536f848e0ba29b6c26105f20e1c1c150d1870e434223dc43f0b1d11ae235847b0cc54dae21e858c905f20bc18953698886416a9b3c0ff01894d965ca936387463e229b0c3a91e014d7e11e8220815302a404d8484a6bb0a5c1979110a6b7014402781d4a6b3324463185a518f94d5e6468c790b4a317a9aac5b901b6074a9a9c2df1e25416e34b905aa6a3110c33a8d8b24961212834c8bf09da169c83488f2a69f397475d934d8136030a9a5c6770d6d3c061328f0081ab0354259426384c6087c0f650978eba23847d98f730df6199c84b83710d9218f480546058cce1bec302523f8cd60b5c13c818d0785458e38786f5108e21143d48f7322c60ef2100c20103d9137627184dca3d31d4491f482b83ee474441591e8a6930b5c1278e9ea68f1a4412e82df0cee0b247f08292a67f238431e933ea64f09847c7532584ba19dc33153178852100a727c0af1c9d421e33d8261210d4c3640d88eca15742ac80550dd89ce43728d1d1a321120d3a8e8c2ed23a1471e31491c68003012400052b38e9a4c3287ec41921f94a6e117929a830705440c15299881e4aca08fc14d023d4a361159298a3c3013494644fd89fa478276cc7571db13b7e02a8edea62b107499352f588424c92970c0e1262925ce0878972a5af08ac96b45af812616ba95dc70f25e94a9e07492baa3b3024c953429b82960a6a8e0c0e7238145d634391d88c7318e48ba4e7d8c9239f296fc42125bd4aae0a99316804710ac01150c180a2430213ec15304f94aa607392e0a547039c95452a181ce4aaa8e1c41b2545467e0a7919ea377039c950454d807a15328d9c1512365460e0709182a01308ac8dd5007845e470a2b9c5b50ae522062dc90088f271c4480345f78f2622021e7c5f7079d4d161229168a53f10a42024471886611c2251c42909451c261c48708803304c400c5141844a4502932c18d24c945ae1ae916a919f1a0c467428584820a12462c715118922b60a488ac8dbb1c5436e42b784760ada548c20d15213e763cc8f9ca497026494f4059808e016284dc0f5249515261d985488c97108c84d45698c9615a2794c4231e5108e60208238a6871a5c06d82d0a61b17d47be903285fb0bf4986534189d648328f4c6f923d1344e1cd8d132539444e16f9112a60f1c6c983533f9f660db299ec3a707554cee2d4858aa3fb0e740bd91fd06e14ce67d78780a15318bc31b91728acb091c85445618ac201a42b2485982020312052c41b0bfa03047e2844f04de0f9442c80a4a66f10942508408a2d310bc316405d80ba158a000d169251a000492153358092053c32953338112020c34882e8814b08ac2fe81e703f5028e07c80dd01460292998c49101a14cbe34786b5265b193425b532b8ae21542994c10d02aa064c09453278922130a992c2372647056c32953218cee1ad296fc15b25bd002601d88550ca600241ef531f81fe4be298ec0e1011e1244955931b9f02130a98cc6570cc212ea8c7c12904de463a98bc30d025911d6080847523094c5622f9182a6271f64095402380860404239808b00460faa7ddc2491f754c4605480a70cc54c3e054844c8947128c20252d982024b6205dc0bb00614c3617d8030a6171a3c22186750cc543060af90c0a613105c22c90fda1fa0f7a983c7911e9d43be3ab90eea60b0d443ae9029200d118e21d84629f3b1c047ce53038bf21bac36f854f26031094202476f8a32145c3858ef2898f456408784c6859f1f1c3ef80cd001604e2163c2cf0cae0b1a384cf010e12) (ReplayFast.packedGroup 6 0x18b2a53cbd517a2185c5e954a5961e2c1430b8b0aa9471a4480253a582064dba857c431215d4cb633791a0a2370e5c7f85063a74a0dfa762c64726593a861cb93629ca700fc01e80411d42394c0cb8ec49d3b0e9474e9063047a3bb403c82ff0e4a1d5ca51911b06cd528e01f80430add459e27691669ecb18a4315808a9ebf13342594e959d2a12547af4f619eca3d842478e98a9434214181549f8d1e015402782b09dcb1c44772421d8d0e0872a4ec43f20d1410e82d9042a7b319dc16f8f570d6e031c9ec52c180824b02846c24f2119472e337839f27820b5c12791cb11ee23cc40c87a904f2066c3b0549b80a201542ac549988ba12448c153dd87723cfa83fc20f27b91ebe94e87af26910ac6221907e85570ac431e82aaa92f0e84a4ac689110d500e38b9402a5671a0412986712565524e2c98fcca9230ddc1a2548f868606ec1a34f9f887e50bc7cf849a9cb3065c72c548d8c7a1e02a45c4ed08f552268199019118919064168640a90f109420353ed85da1bf49f64ff78e323fdaa42c8f71e214e0638a87808897112c06c84baa04f0e742d3871709da05ec2c7940327011e36383878c91e317cc33390270eb9209641283728d9b1b2c35f86c50d9a23c29cbc66d0b264e5a8b8c39d110f221ca4286c322e1521680586bd110d520e3378253107e23ac2cb817b0ec652063618372a8ff19a437d85930ec54f8e2f9875104a64f8aa3ec7ab11f22244848947b873a457a9f5c2ed069e1bf49f55479848a081aa3bc30504d20e128e5c68920fa51a442286bd239548063839200a8033dcc82a84ed0b4e500445f4ff78d063fdaa3ac4ed0b4e1c5c85f533b887e4ceaa39c5990cda440aa38c09b00612106344839f0f010dd636786c7074221041ba53f18d9e1b1c360933f873a42a685493f1267e0ef28d8c70b008200fc19144d189a246c2844d08928393d3e3ca8f4ea8df012c45a506f8d1a41baa36c617119d51ae367858ea8d34314828907ca8cf1a1430754578be6515a889c67722255196330847ea8c73c5c2fe8ee2a8c340a48d0545f87da1b7630b86dca8bb0e7485551498c2e4522a2dc68f0961516607980ed04f142d682a90b48f131c3c1ce8788a8af19ac7c242f585ea21d2a2ac6870d122d8a3c4c7890eb9514e21d940ca8a31c5c577544f85a60aba8afc77f0efa18f48af44ad8cc212b4168544d84ae4e6a1d9c7950765512e13083871fe151262dc84b2a88f16a47b850118b3240429c3d3871119511636c88c2a7bf19d482f5163a2c60f0299cc6870b521de2947c5a7267221b227dc43f09f540f62bc87030e813eb6213840698130f7428b4c0786a20efa5fcc66d0b321d825f7c4e108f92b0e219928e8607479c181455786a21be439644fb8d0e41a2181c303180d10062cb942e860710041818795181110061818e2918110ffe06d905b1f6a134c203430397f247545f785a709da300437d8717158642fa133c5a71f6d08763878778814f051439285bd0d2e036c1d78fad03aa4f7c133821f043a0c0c27d85570aa6029c1ff86ef059a229c1a2430382da022c21384310965099e1d785bd1ffa40f49a1840104ce0c0a9efc0db0d2e041408193dea3ab15b48ea50a789e6429a561c597158522d611288b4a887023c065531f850e4c7aa20c04b20e950fe3808768a87b10b4021804f01f2159214dc0e30536435c941543b887a19c40578465082e44a2a1cc1651de53cb61dc8f2ca86f19d427086b4a86b030c9a6826b070550ce34f809ca12b19d489586ed212a417aa18c4cf0d1e41ba879c26521e550be27685a51f1550b63028fbd21bd50ae0b9912aa25316548945265a1a64992a14c5a51f6d508633a9420a84f042c93553f7887a227282fc75720bd0f8620d83e0a62b039c98a533181ce4cc28ecc0e523b1470620891c0a7a71c5c9fb53b58e2a4f4a9d6c6752769446632d93aca10f19ac88c438b8716421a2fbc7030bed50967e4808b009e12ca8dfc04b237d22c6335911903ee22c2a11cb89173a0fd45bf542189c21adaa0fc6750d624bdc35b53a9815e39723f7c0930fdd16ce3ca85b29e7316c49d445b38b663ce28bfc10b22fd507612b836ca8373ef43b1541987a20faaa0bc7d7232d505630a89938cee1a444c954138cda199c56851ff8d6a11fc30a91fea2171a3c88550e9829e43a2a03c70b0a2e146c1f49406a823146c28f857707d5503e30a9320a73b19b49ce540d8be619a4a05c7510d12095c44e53eba7d620eaa04c8970c814d3e0b9934ea77b4fe42d493bca80f04cc045540584ba1a4416f82c8a807424447d883f0f5613b42d38781280318ec2c753ff89e615b42a885530da63ca428e53fd8ce61e6c45b53fb82f64dae2ca936a8c7f05ec31f53f98d0e16a43c053f78d0e16ac3c053f58d121a1c5bf53f389c217b29f8d0a921554fbe3cf887109914fb61b690890ec54fae416830ea7d3091c7ed53e79f9a400478853718ea2094c21d9370a7cb21b47d788bea7c719ac3dc482190423a7a8c3c09b230d4f862d181d2a2e70e84344825722e54f7e82d866105994f7606382d0a7b73ecc451539b887e4e6a9ecc4bd09314f5e34492baa7ab19dc14a51eb9ee63ecc8f553d38d02184a459c2530cde22ca9e8c8eb21fd3e9e7d3845086070c041814839873a20e29e7cf471e9a1ca4793478d8ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x45e2528ca5d0bc2294252ec6df0dae1d0c354874094a307c452e86df0dae294439f86af1d2d29766b58a518d5a234e3548a9e83e31b7c36b861511a652cc0f84a4f8082196c324829704060404045480b88e60faa3d9c6eb0dae147a30ec5fb0082090471882068c3317e42a2840684ef17ec15b91791c761b7c37686d722de52f4142832102260714a478ed283e31854324865103e21ad4273861503e2192432886b30d6a1bac2fc86d7286e29420f8cd3303e2326437a8c970c3e187446986df0dda0b4c13b8b4f218a23b43d687b3047618641a1872926f91ece46981f1193229342fd8277040e53348d5427784ee07c44698a4d1932202c39487b31b7d202e6ef87b3a97a47e213bc1f11932234c8bc8c970c3e187469986df0dda156c0b186190aee42c417182e71dda428c64b8b9b0d0a0b4c37a8a4f14962d3c174866f218a093c06f93bf11d20d541a8881910461ecc13b82ad10164a4a30cc2d3192e1c4437a8a4f14961b7c37682e505c208ec5a78b9b068619bc862937b049e1a141cc88e911ce51a440c8823112e03a413b82ad0e5e3de49498355229d07c64698e3b1a661b7c37686d70cce1bec53182d322f2186452e8a61193a18843119123234223a447688190f5a41c417282e10476368c5cf834326f64d241278399294e09dc40b83c3064617f40f8872906aa03a43d98813042e364c2858d98a0e3186464e861511a6420c5318e3b22f2448c328864920e21ac4a6391ed020e057497250719a66234c8418a630c3232743338e3b22f24684473887b026e1b7c32886590dda1b9436b86af24be156c0b185770ada022c63c8edf191a03e43899071096a4d5a92fc8d32106298c30c8c9d0d5e34cc71d9179224646ac5308a5d0dbe1bb42fd925f0686088416f94cca4bf199c8d088ed0f5a188c31082d30bf60e6415b88170e520d546c08d991c2a0f0c0f380f1252d46ae37686d7063e529c1a88dbea247327484186ed0bf61b5c8b794bd04820c84103815d05ce022c6df87290aee377a30cc8d314c645e48418d330df6199c71d86ed0bf61b5c30c91ab24be45bca5e828504820c84103811302ba09bc80a90dd011a32d46ee875d2246116c97f525fa35635dc4698a632106497c8419118a357420c88c81ef11a6298c8bc90832356497e1ca91f99c761b7c37682df05ca0a1c77694c3068546ae0f786ed0dae0c7c6df94a700b6497a841ca5f0c2e29aa531c6150c9219445314da396aa185c5a94a6d8dd61b5c2c8851691a71854324865111a6298e35986b50dd617e436b943709ce29462ec85df2105234e6d188d314a2298c30a86490ca21ac46f38107048e1bac2fc86d7297a456c6c485fd1c06010c21583eb0aca46aa528c6150c92194446986b11b46091c1698d330bf6292c5278c971932187430f86f514a238443068da10662088415c8d31132633b45a790c511da1eb41a68de722b63444085814902721f9483a80e3078d29465288a4d020e091c36f86ed0dca1b5c21290b10aca47e476f48d39b46091c1a68d330dd629b45268a51192e326430e861f0dea1c44a7088d3277e538c2288f6b0b22501c61b54e3992e1c4437a82d311d2239c47088ed1032225c7d987ad0e5e538c5a782df17360efc1cd94111809538e1848a4f149619bc1e3815928223014129827904ee03a43d886531f861ff40fe81df03d206341b95411949a44629dfca4d05a60b8c1738b9b169e431447687ad077e0e6c88c8c0491a71bd45288a4d069a156c2bb85650e5e0b9c46993bf169d29b6a088a6394c6185c5365411a9c21abc12382d30cb21bac32485f90dae5394a7185d50aee5044435848501fe1592a72c34d22b60c6ca52875d1aee23b42fe87ad1bb20f1c2888de1031e066c69f85bf1969538e37d86df0ca2196437585f90dae146c28e85c50b3a0fac211854f0962538c30b8c3b191a31e49ab8fb8a9c730fc6488c7d2852318aa70c6eb0bf21b5c840923b02de059c28e851b29bf16741f54da385a60d3469986eb0c921b5ca6d8da3008600fc01994dd8e721472a6dc6df0dda2944a62c9b50732205e40b875c9b4718543ce8da2a61b431498693489b47194432486b11ce2041c6af4d338c2a1b7c32886490dae326c53a8a71193e185c65094c50d621acc699873f1ce2041c6d154c59936327c30b879d194145e636f86ed0bf60d1415b9178a41348246a854c38dbe196c3768649052a536416f82e5068e530c0a094c4a9b3196c324829505be0b9477654d7951a07dc58254d59c5a194432c86eb0bf21b5c28b8e010ada15dc2ef85cb080e386c71984b11c1e11642468c1c81b3036425b541ba836180a604d0df0c06164460454d383ee361aa68c23f1dd93b7636f86eb0dda1b9436b81af03523b72a67c4cd1e51533688c8394a53f17e494f54cb9d2e35aaa64c1410241531e37686d7064638e46c48dd31a220c34a5354c5838a3b4aa61c6df0dda17ec110948ea983044c769527da4fa3562a5fc6df0dd617442f1854ea97b17ec14194bb8482081aa5cc6510cb60ebc82981ad059952c636f86ed296152de36f86d7296552d619d82cca96715e43a154b1868606bc1a354af8dd61b5ca56c42d0a3549966ae8cbb1a8603a40a89264a4f7002c8d94dc1823649ea6d4cdc11b520eec6ad54ab99d637cc1548d9ea7b31a449ec54a98866) (ReplayFast.packedGroup 6 0x1594a6290b09347092c8b449878406068c05e86eb0bf21b5c1af835d06c2008c3d08441103e10bc39d8803a4560faa3d0c6510c921ad439b86b6888303fc143931f08820e42101c203103e068c05e87a101fe0a1c98f936f227a0e523d0c6510dd6192436b86b30d6a177c28e4203817a080c39d924c888344f49b74203817a092c40141a3817a068c10187a106b2110418d8da3017a068c10187a108820c5c40fc1f11bc9200e37586d71a6618b2220c0bd0346080c3d0835903e21104401915b1bca18b4a54842f103d258e65a8dd908b6377240fc6590c92120c6bb8cb51bb2377422d8b2f04e2298c6d348038882068c10187a10dda1b5c40f4441817a068c10187a106b21bac32d86490dae0a6418c84410cb619240d182030f420a6405e831929b209bc18481f1198e361c6cf8d711a1e45040f388030fbe1eec1098963065a52ac6f9839b1592495c0cb8d6a92c749c469747a1817a07c432d8649244e48b47a883911bc9080e0d180bd03e2192493a835f06ba0d8410187a104de0e446f28d770c520cec85881f713451e860d180bd06ba192432d927503e2080c7a880bd06ba07c4324896307220cec6f24203869a196c32487a1130e0a54101498782060b8c173839116322d3c5ab8b23164e0e6c12b866727da4fac65a8d590336535a3d0c26f04070e446f287371bcd068e0d180772231068e3d081a3017a0d340f88da904de4dbc4c38b5f05ae080c5cd4b5f8bf636dc658824b29a251e43168429085e10d401a80e91b1a35cc20684331b5a36ac6d8804b044a36bc1e581590f62116c7f142038cd62e945cf82031745261e05e826f26de07c493a835d06c238c44c2898717362d7c7b294d29c6302f41b0835f03e20b5c7188db70c5242c2718c0bd06ba07c4324849305ae268c19d8db69b5302f432d86492232010403c896105320a541c390811b1f1e7401947a18f424464530c52f12c11e861379363017a0d341cb835d28221e8488c4203840646823d0c6eb0dae29c452f87a114d61bec8828203a0521e4a0d1c0bd03e21b7c32c86eb0dda17e436b81a3074644f49b189b5255a080c530911923aa06ac1ff8a71149a297c29787a1143627dc37d8961220a48444674a61817a07c437586490dae35ac125833b08831104316433b86c21cdc8e342038ca2192404182e3294603dc07d8d6b0d6e1cdc95841a3817a07c40d1826f0406020c19d92b106ba1cdc1cb8d590ca219249d281050d6d0cee32886491ad64e9408286b4840709bc32d936f04060e5c1ac83171dda1fdc80986df0dda0ddc19d47f7995635541388d508407196c7f841a3817a196c32485fb03461fdc101922704860a5e1038317052d1fde36f865b0dda091c77683a520260cee0d2834a8407196c324829512c244620d1c0bd03e2196c32485fb1ad6356412581a3070e48b410182090529080e0f88d6b0c921aac0199118834702f41a681f1072e2d3c5a98b5706ba199c37d8b550e22518439640bd8cb61bb4324820314c238c493e80bd052a0e5c8388394817b2984718820324fa00f40d1833b017a09bca664441885e34ca19dc30914c238c493e8393007a44620d1c03d1c761b7c37685fb0bf21b5c2df809b064600c41c9811b292102f601e8a611c6249f4a668a611c6247b41018e3b017a00f41018a611c6249f437686d703460c8c88c839283473a2c2c88a611c622a7c101927d03e2048c28892592356068c5888b05156e2c2c33386fb0eba50b41c388e911ce2b243da8823112e05f4301833b1d2e1aa422087930f3a2c3a220cb0b0776055c1db8daf1b5203c420b83af28de2a8c3428ff886772c143ae88e11f662c2c4a28d571aaa15f41da8da9075e2a8c3428257283a23c422082f2834702b401e8a611c62080c0f8817b0676068c3fb88ed2232303c3ae8c048677496454f8e9703ba076c35490531b4a35d46e38dc30772105c6d4946f0676363a829ca9f0d5249641dd83b71ae636bc6d58da9082e51bc6c6833b867608fc82951ed9a7634f41dd8d34a35717e428881230b2202b401e8a611c622a7c71d81f10ca21bac6438c93179a2bf4646875d11d223ac84787f503463a5c2e285d50032230c80a92cf18de112c4678c56817b194432c86ed0c921b5c74691ab064602f46438c9315fa199c37d875d0b3223a461887b509c247fa05ec03d23da2c442ca8131017a31028f6c03d0b2e164c56c8131017946ae5eb8ab70b2e2f328a7c7112609428e11f82209c6307c471882030dbe1bb4851828729b20d0c1d2914e84db09b467a514f8dda428c10191f923620e4a851d0a30729448e11d8eeca1471bb41cb9071a3624462530c5fb14c245e4a58823b04420b7c8388395034a44f2838ca6103e238c66f28a638d56379a530c5fb2962297411f8a608afb08bc1198d7284ef21741fb420383e2080c8b7918b0af9080e02086df0dda17ec1018241040e0b7c77682770685080e10181f11bca0914531927c840707c42fd94bd040651e42bece9714ba35aa101d4bd0afa07c41018a632996080c18e8da38dd61b5c31693451a6710d428e4a638bf652c4530d4b90441297632886490d66179435a457d8dbe1b5c2be8a518f3a1d022beca511c7619443248a5d0d6a45e40b1857d0c3929760208e3b0dbe194432485fb0dae18a431594790e6a449435b808b1c6e)) (q (ReplayFast.packedGroup 6 0x3ffc6d582270096293c01b8cbb2272499297fcfff1b5647146c98037009648b4113918f1aba05441dc8ded24120a8c0df8cdea413293c32987cb0cb2192416e826f2272380c6ec8cbb2496337c9418d43269a0ddc23f91df8eca0e528c7c1230dd61b5c28f916d8bba380a89cc5fb04de09c48b68d7a9fff085c8e28d93245a293c86680371ffe337c89c8cbb011e463c6ae91df24124bb405881f104de37f410193a51af60a7411281af0bae510c6918dfb24334cd43e55209832206a46a151dfa31e35747ff8cdf227232ec0478217238a48b486686510cb6192416893a504de02c40ce8dfd0b8e17749df86b0a31f44e465d91c51b2648b40258a4f006e054490481971af6089492251399ffe337c12391c51b2648b40258a4f006e194432d85fb0dae0a1407f8d7b044a3764143931f05d2350c14e82d1012644e46ae81510ca61f2c0655139a2720ea48ef83949fff48648e28d93042e48b49f58a4f25fe35740a887d5219a32ec0cb918f1af6089407c824705d20a747ff52ffa38a495a916cdf901e6039c076922d1b55486690c8dd8a38b293c6fc823d1dda471407980e71b560ae466f4a4f881a293a8e2d1c50662348c0a492ff006e41d43f29270a38b08f4776829d0bf64df43f287cd238a36ac15c8cdf2886034465d848b091e0a146fb8d7b253e08c470051c5845a35ec9ed8fe0842f1f849be8216a2df092c39d94a8949f37e420e90e51bf61cec95842179b26012c40780370dbe194432485fb26ae01441968161238a1e2c01193bf1c02368411582170c1a37dc8b7821303ce35ec02092270486081c18b8a4f21ba109c6fc86b51bf60a140aa8cbb01da1ec28b7cded0dbe19443c5839f0045086607881de842f37b410c821705420e840f38dab060635ec8b790d104054efe6ff8ded0dbe19447018d930cb21bac32d87370d524ac43558df9085210d46d582c91bee12c42a78dfb054214a42468b78a38b0cb46f6880f277e47140f38d7b27d7489c9edc3171bb147168e281c719bd4efe113822b1b564a4c70053578fc24d5a9d8c5230bf214ac2988dfb1f5a37da9bec33126af49c46915305809608ac3d852ff809601246c983311a454966107834d29613ffe0258d7b24b2079c7ff52e58c2e38026d0c40d1b421054962c6191bed0c8637686d7297a0c848b7525f8dd61b5c92f8e02a52f4a4c70087291bf6178c70152938d56380a93ac5e51c0506ce1c981b30709497e2ee85e30a2d493670185e51bf148b66ec8cdf1976486604c80bea423493c9138d030612065c0a88126a41352f46ec51f9811e17e495092c51bf2122c24a93011bed46ae37f86fd169945a64259032a167194432d94b529a1375e07180ef19b136fe6eb8dbe9a3b34740898cfa9a6734cc02986510cb60ea48598d338dda34ca8aad1b11341450601f85fb0bf2028408a8030a23f071409050ed8dda17ec36b91b1063e0c8414294c0a0e3346c697860d1a4901be2df806f25f1414e3248fec9ff338c47034da99b5235827f1c48b1e513d467a88421083e38527a8d1551c4911be2fc846e9c63386c3068d969b53354c3068d6a9b13362471c4da38cce1bec97f90de9b43106c2108dfa9b1b37dc2fe8d7c9b1336843068e109a67298c8954a4f8c92196c933865101160b9c9908a4f05252d7e71c8e030bfa3622536d2091ad5298e0c281872029261e7f4859d24311e8639b824b0dbe1b5c87687a091b7206c13d481fa10e4f6c8e84739886a0cea136c26d09bf065c0c68cf28883194432486b30d6e2a7c12594a88677092431642038bf652ea0f8ccbb08ba37e20d1c6590c9217e4930848507d502f61a88d128047479c05e81f10ca2068c011833b0406379418c92af247a110401294370181080e05e834d0406327c0118ca11936137c3c988db0f5a0cec53a81a303e2194432485f91a1e1ce440f923b08821ad4a1b85d907d6535240fc03d069a1944324830906b20d6c86e8e1b0d6a0b4c98f83c72762353a39cc33b103d137e19d81f11c710cee01181a3017a1bac36b824b0c5a268c21a833b0d5614748ad8de68677092c31684350106268c91686eb0cb6192436b851d0a2e456c18d859d05260312011c20314ea068c05e86510c92008c39b833b01fe447a011c0bd06ba0d841af81a303e2194437586490dae137c6f284410d6a1acc01194dc89bf02f41ae836106be068c0f886510c9237949578441004a1ad426f81012571137e04184df0181080e0d180bd03e2080c4c3835d16be1ce453187a108823792531c42b086229b4716925b004a3fa239cc35d06be059c32886eb0c921b5c5318d330d6a1acc01187390a2d34ce01e834d05a603fca6d8d5e96bf02f40f881a30406261c1ae835f02ce00f437585f90dae18a439d8a630a2e008c1f587a101fe11047b28fc9009e527c4fc8ddd1bb6123c66e4a6382ce3fa401292b924b603fc3d04987930e092c916862d1346456c18d8083086a298c375865b0c921b5c14985170b3a03124c3c6510dd6192436b898716be091c35a86b30bbe176428b4987930e2d7e8ad8de4930f19442fc8089048e50dc1f54203834602f432885f90406261c4d1881f1a660fac5af8247286d34ce328864908561ad414383e926cd2d7e05e8203130e268c0d1803d069a1b7c32886eb0dda17e436b83eb245650dc0b782d301fe) (q (ReplayFast.packedGroup 6 0x1546ec8d17096a197c6b0454d99be0454288850b008e031c32886590bf2388c7158d691c3212dc20e80e71e523834247806f07d615342178cc51c6600d422e84c31bc621d495692f51b9901be0b28ef3022a19643248485015201bc0c481a921a1337e2fc821683e3001c28881f11ace09f465dc5e51c5d09f62d186590a22031c32884b71e5200ac28586eb0b461b7c794854f022a010c32485f91ace388470581650a523bcc6228c4713ca405405483eb085e38b430b8c4906ba52da0f8c5a3022a001c36f86510cb21bac0f885bf01360154a4d92d9031212c4015903f13ca27a42d3802283e3001c2fc81f1042f10ac27083ea83e3168c32c8591000e142c06386510c9212dc2428f290056004637585a30dbe001c794854f0b2200442f3402b8922125470340118022304c2cc879b18a9004632485950b2e304460d85a70f1e008a003c6df0ca2196432480071a0600446fe802b04fa337c10b8d43022a32ec6ff8d231aba17842f1856d1fda37e423f84b70f0612442a6802303e2429460985971595364e8c080b09a471b7c3288cbb0056348c2ef87830046085c6a180111bfa36ac32c8dff04fa337c2b683571bee12ec24a8add0b4e2b6a691c2171a8600446fe8dab04fa337c65d8dff000e340c08a86590c9237e423f94991b2532ee0038d03042e350c08a802b002237f432c86490b9a17246ae847f1b56153465d42178056348c0158217002237f492f8d5d031e09f466f8dff0b0a19643288df9096e124456e4dfba45205fa65dccbb04fa337c01580111bfa172429f8df903e237dc247918284fb00ac13e8dff1a47172c701427d9a460044324865904fa11fc02780071a0645046a18dfd032a44e2691c0111bfa013c0038d032282350c2c286490cb209f423f832f03e22b3a202c4270c3109f601582178bbe380a06cc52d12e500ae90e80118022001c68185f90a0e37ec015840d083a104c6fc8df709ae1012015c02b220e37e2015c0071a0600ac6a185071bf620c466f8115042e12f470185c51bfe036413e8d2300a216fc65d856321b647e213ec0071a0612f46fd811501b2158c43e87df027900ae015821704fa37ec700859d216e441e2ec8e02a16f01440038d03007e044c80a808d1bfe37e406c911f01e2158c43e90d90f8e1ff495081df19be063489c4e019bfe09f46fd8d232762043c70185d91bf237b620e90e8842f001c10b8d029bb31b7c375805100aa15526e1c04f220d36ae0038d030336376465d92ad1c7616fa6d0c295072d364e2a68cba9af744c485b4a4f82264052485c19b0296077a418c04f22810d5e2fc948684fb001c2838d02842f05642838dfa81b337fc0038d03007e194432c85f90a464ec42948d231bee014420580d92029001e10b8dc3000e36ac8c783bb1ab900ae2e28e02802345b46ae40078022001c0158cbb032e06746ae916d1bf900ae10b8dc304fa49646c9802b22f248b4926427d8022001c8e29240805700ac10b8dc302460c846bd830d0022054c01b85fb056e37b48bc827d20ea20c41ab83b7252e357213ecda1223e38043568df88057012c02392648023085c6e18123046608bc6d583211af5001e5278df9042e370c0a980071a46042c0158cbb04fa049c00880f322f236aa13ec2171b8617ec184830d1af63764146820a8057001c691810b149e37e410b8dc302a603b4008812706120c349038d7a8023042c0248df9042e370c0a980370bf21f4c3ec87df20ea10342088df70056101a003ca4f1bf2085c6e18153024600dc37686d700a2447c90488310fb248b40038cdf008e1ec47e1890b1af60c8c186827d024e350c084801103f207f49628cbb04e236ac558835725264b92962c5fb0bf200f4a38490b949e37e49168037223e085c6e18153000e337c02387b1219a48243ec80510246194432485fb0bf20104190890b0612049c084800b021a00c46a1809b197602c41379275a8f21ad2485c21702460c846d580471b86054c01b85fb1fc2082c6c9826f1215001e5278df9245a48243ec911f00a2085c6e18153006e17ec93a8dab000e35ec0208dc11a86043409383091fc2462c1058dd91b263804137828d260a32ec8668ffe800f48243ec92751b56293c6fc922d223e014410b8dc302a600dc186827d024e350c00380111b821ec401e8fc3197609c40fc5275842e370c09183211af609f40dc8d42a45b039c0788cdf035a3572904ca4f245a4822932ccdf1b26484611d82b91dd948265278df9223e085c6e18153006e19443249075009a012c0238df71b26337c904808908523bb415c86b4a41300dc5278df9223e085c6e1815320ea01346fb88630bf2101424584c8a2730cbc65d511f881a107420892c51bf53ffe04880eb0161293e93282171b860eec70186af1b55085e09186d70dd6147c88f8dab24ea3574077920902a23ffc52782170faa433432d864908ea32ec89c80b12322002c1849211052a37641cb87651c0549d693a8a4ea4cb49d46ae52099ffe293c0cb8199197611d46fe51c5a63e376288fca4f0d5e380a7ffcd431ffe293c10b87d50bc2176c6fd93291bf93ffe6ae8d43042e1f544134a4f824600dc37586ed0bf617e48e28d93009648b47ff8dab044e463c6ae8151077237b490482a319be013c97f8a4f007a026488f8030949f4bfc8c791c51b26) (ReplayFast.packedGroup 6 0x12d46ae85c7000e11bc2828df10322330465f86e9198937c6003846f0a0a341c6868d090dd3123c3744db5988a141436f86eb0b8e153a6aeccbd03223412622c46f0086194432c86eb0dda01547948f771da612dc288854b0241210e003833908de351c0638d45091e351432c800708de194425a85051a921b7c37585c70a9e3534374c5291bed0ce6063804310863ca43748075081a10ac21694af1da604240898c450ba226646ae8d451a8e353424783389abb34ec0ca8e2121d234aa69dcca721d23302622c6490cb2121436b8769188a38bc0ca8ca7197a330465dc52d21d131166a28d471a96306e24785208dd3196432485f907d612142f088431e521bac02380c700861b5c28d86e900e6088c76981090226306c6a48ca91a8a3454209803501c2053c29685149837306c0ca8ca7197a3304296841321d1306e0238e0b19863884695803501c2104c0a78fdd233d1ba637586d70a36192432c85f907d61214082880710863ca402190c10dd2022c60d8cbb032a32d418c8e3a9837011c6a48ca91a8a3454209803501c2053c2968d3f06320c7469e8d37045e1452403c0430dd617e4043808500e201fc0b6880707d5210e32c8651018e210c25a85cf0975210e32c86490bf2108c1f584cd0909004606380070ca219640f8801110173ca47bb85b1096d004600380011b6a07c40088e071a8a202c073844f08f2382c0c98d050a16382420e85618986469c43840118002004400385c70b9a19640f88651018e12d46da8561089e37c407384110362130c43a88710fc61f1c95492a31a923454005919e900f501c374c6eb0dae0fa428d8165257204d22dec5d11c5d158637580fd0bf21b5c1f580c50182146c043842f23ba009409a936d0a42352c36f86eb0ac206c42aa45218a42306c2cb8c128ac338842b0817b17c614b40d88d2a8ac338b46278c510c2e1c1462945218b2a166462a40118cb2001c0f88651018e12d46da86df0dd616f4290850b0a22153c19c8807089e34ec37480070bf20fac21792a90f961f4486c88430ac2004471045618a5216b46228c470ac2185c7164d3b8022382a403c6eb0dbe153c32c8651018e12d44038e071c1237f47c09314900f42dc374ce151c2e14a42c28c4286731bac36f854f0cb2194406384b51a9235146a38d4b0a52039c621859506724c5400786e910e1148600385bd0cb207c432880c7096a36d407e80470bf2357441a842d07d6113c8298d451a8e33cc0738411098634fc43a887110a6201c3e392a3006e02340068fc5017e09bc1468d3b1a6e08b4290812500d5414e8298e0b1c2e42de07392a90fa2214c95b50538326341c68280e70822389e98d92a89abb1b7c375800703e203f42c8850508f2153c06291dd0bba384471385291ab916f66a68de31c1a07c470c841101ce36d42fc8dfd0fa2214c261844f07d610bc2de4dfd81ce45622dec0fd0ca219242de80c49b6b07c42458f291c0207c46da8dee9be307c46f7c5d11c3936d62458f29091e1744708480b83e203f432886490bf20fac062842f1bb616f614386b483e317e4215880a8003031c00386510cb207c400085bd1bfa026c96c84b71e52380436f8dfd1a461bac00386510cb2031c04d92d9096e3ca42ac8d4301fa030497d91dd008637bc7e98db520a6008c0d4878a9b6b1b7c69186eb0ab24bec8ee8e0d1bc64c7c0d48db5018e194432d8df1059a0a94a11859716f5414e0038f29133205b432c86510b4e27a481fc5e3283d3f4e7158e0b0a6234aa6f7c6510cb2031c25b86df13ca310c62585971a1638ac70b8d2b115a1f940d48a630f9a1e2c6f78be32662380e1d080229bfb001c32c86eb0c9217e436b8dfd295e0fac28d85e1090937f606380070ca2196423784b71e5237f4700c02b1bff38642478e0c9bfb001c2828f290dd61b7c2a781a5133237da6fcc6fb0cce506a6fbc00708de16442ee90531ab926664cc8dab9b5614a42958d249b5738242988d289abb19443248c451896199c37d876311d21ed430186150d6116f600081f1008e031c00386df0ca219643758d6919ea00dc26284b71ac63ca407384911ac23f4c2de85910a0a35942a781550a52311462385ef1ab21d9462586670df6437c47487b50c06186c2ba4d438bf2026c23c90f9259916f67948d6119ea13146b48d67033a32ac6918d170a624de47948fd30b7a33d2691c05102364b12262c5f9085611bc1f58d6708e61312000c1f1000e1bac36b800108de197e2e4851a898b0674655400183e2000437586d70b9a02a62e3851a800307c402380070cb219242fc8cf51ac6039c000842d0a0a14fc0de83eb1fa6358468b844f090a02a424781490216356405f8d550cbe21d4262465f806e17ec3eb86530256088c1168309041235422dec10b029217e41f5844f2486358c2a6c8630989000606380070ca2196400084b50b7a3dda000cd631aca10740f88cf502aa197c07380070dbe1bac7948d61091e1534962811b0aaa345c2968c45188e340c6b5861b0001340e37585f90dae10bc401454d83e233d4655819d1ace17146b641f1818e001c02186df0ca2196432485f90dae142c08a851103e2337c2a681ab1aca359c6b1865f202a16fc0548cab07d6117421784231ab235ac25a8d61255a123c6ab87430e52306232fcd631aca031c328865900a2)))) (q (q (ReplayFast.packedGroup 6 0x201c19c4001800e000406780d3000e084c13e80a90a2205942458f29005637fc19cc5d10c9219642fc83eb090a03f436f86510dda507c0288053036e0d2a13ec48b1e5200ac6ff86510c9210bc2e886b08153122c794802b1bfe1bac36b80a909163ca401585cd1bfd09b670d848f1c1d085e0a4917e8427337c00341a39b12282a069c48b1e521b7c37585f91ac2123c24a8d631ad210ac23781f107d632ac227803501c24bb43e090d901a6142c6b284130346345c2aa852d266a053c57682230ace187c393862d1ad5068e4088cab01c200d402380c704fa35ac35690b31aaa354c1518227042616f40f38d57249e3542069c6eb0dae197a067c001000e033c0698d61034617e421183eb089e3ddc7948055018e194432c86eb0dae358c25b853f0a96359468b841d042e48ac2df86e91a69085e22786590c9232ac24292ed0a221f04a0b8cf4834717e40d18d6081a7001c2fc821701a5068e21594cf07d5034e06380070ca2196440580c70ca2196425a8adf0cb2194406384b50bf2001c069842f07d609b40d1859d100d068e003842f123217e41f586150cb241e425484e503461644622426d818e194432d8249047e36b46ca82cb05462a52069c0c70ca219640c884b51c1e194432480d28323194432c880a819f000406380070ca2196432483ed03220ce413680cf096a386c069cae1106a2b7a067c0cf0bf210ac1f5844f2305033e0f88047198e10540698cb101ca08d406781a503e2329c2a68ca50f7b0524a13454d83e2329c2fc842b07d6142c66091f30a5a133456d40cf81ca10ac0f880431952033c65391590f961f5c3f187bc819f32a4049823501ca10540828047018e0144860815f1da604240898ca524d6054c6598fcf048632bc65682a303ce033c80488130f9d034e0f88cc70856031c021854d1952024c0698061019a1f2c3eb87e30f7a329c0288ed3114e044c65981531949034e0f8841501a60a748918caf055232e40d78ca907da329c08785cf0bc2266469d454d87da1532069c1f1018e010c654809301a61f2c3eb87e30f7a329c0288ed30212044c0948ca48a9b17e421583eb03e211bc32493770b9e17842a6426d8bf210bc1f5844f07da031c32886592306357425a8cbf08f2201c48c84a9049208fc1368daf0546365a6aec1f10d5233223ded197021e32948cf850b198109b62fc842f07d6194432c865b096a32fc23c8919100e2a5413684a88b7b104c99143398bf2358c215846f03e20fac655844f006a023c07080b30f821ef43e380cf053a0ce4a688d5305461ab46aa43398fae011c6b5841504fa35942858cf5232e345c19c8d5702a608dc32943398662354c154832d1ab509f620a8811008e1bac36b855b25ea146c6ab924f1aa208c499a8d17065a0cc46ad92d71aa506461f68001018e194432c84bd096a064413e80071ace14141f685f915be16f419c8615085e4984622cdf915c916f66b283ed0dbe1bac68b85550a5a2b6a19ccae115be1b7c36b8d6b1b52185c57183310e8509f60c8865907da194406384bd096a0004003827d067216f41f68c451aba15b456d4d5d95ba38ac36f86511fa6169c01181af0f15311671583ed0dbe1bac710854f0a522b6a19cc0fd0dbe194437585050a2211e468180c523ba2b942e385dd0a9e1e0c7578add15b6008c8b38ae284fb001c00081910cb20fb432880c7097a12d419c827d0a0a171c2a6c6df0dd6153c0d2899915b509f632c8649090a306c13e81ab1c550ce632c83ed0ca2031c25e84b5000e246402186491da6153419c848518350ce600383ed0cb2194406384bd096a24640218ed30a9a1b7c37583390212039c0238505188a171c2a78e2315ba2b6c2d380231dba1e2a622c0070a0a171c53f8adf07da1b7c37585fb0a9e2b6c2948d0d254a088c0f982071b0915361f686df0dd6142c089855515b61444710852d1a550ce632c8651096a2b7c8ee8ae50df6199c57086510c921d8c47487b50c06185441a419187da104400080070322153419c4c1b8dd617e436b94ad07d515362c8865907da194406384bd096a001c32485f915be2b842a6848507d62b2c217845d198e20d630b8ae30f3a1ac22a6c0070b2219641f68651018e12f425a841101ce011c07e854d15ba210c403891907d212a4111844f122e2b8456f86eb0dae130c43a8653106a33cc28d81530af234f457189a30c2e353a41ac50b106a3522421cacb018a164c8ee8ae4906b113c1f484c3095221d41118653266a056c68a8d3d00b60c6469f454d81fa19641f68651018e12d448c85910dd61b5c2df91850a36001c2c888071232194432c903e8673196432880c7097a12d407385f91a6a0ce46918d17123216fc67a8835085a0fac22791970a9a1f6241ac59110690ce60738cab011e117486780b284db08fc16541918126104407392a300231f4442984c88003001c00080111a6a06440f88d6301ce09b46b3819319ea142c6b2841d0672113c3748d61091e389a374c0e71e52122c2b0433983e2358c06386510cb217e41f580830846031425a8d6123ba306a136c1f11ac6039c2fc85050a2211e46b28d0319ea0fac0aa8d6b006e020c2118d59018a35841468287091e3afc76141919a6a32ac13681950a22359a008c001000e004419c8511000e031c19c8c45108636d432c846f0ca2) (ReplayFast.packedGroup 6 0x17e4003842f07d6201c07a8e08900f00040ec80070f9f3ca479c8f7681eb001c681800103b207c421785f907d6201c2df8d491c2a113c32c8411099621c43e392a919ca03d483c92f704961f3c6d8480780e6200e316879d0be11fde46a8d471c0e036606c8d268f9f0eec6e447bb8586331c6608cad02b208c428a465f81de03a4658456782b2052c694454b809a012c6ca44c59c361174663433b88ba4bb219cc159059b055c6e442c3807200d465642b1808e000400381b303be0a743fc87ff0f8e45642458f29048a41d401c8d7f255235f2122c2231dda35c20d9d39125050646078927682c3123c8de40b7806e00e467b40b58ca219648a9909a801b389493f8e0e8003003405a80b7000100ae6a4802b1a9d02de52e806fa422495a015c7291a79000600380010056003405a85dd00de1bac36b85e30a3501be2858ce5016e3ddc670806f0a52174467440b7a97e17940c8406fa3ce3ddc6708ceb0a163394210851119ce19442fc816107d601bc66885e5056202dc671406f8bca01ba0b0cf7719c2142c67286510cb201d421583e919c612d405b8cd10b7e328c22e8143959a30942cb8c1e816f04ac66781b119d216142468c42816b00340158001000e02d42f180b719ca17942e881af0352338c0c88ccf19a210744cc812b821e43a205bc6ab01721b7c328865b0dda0b34a688342816b00ac00685e3000e00ac00680b5016e1bac36b85dd0a3502de07b804f085e1aac2fc83eb0086196432d86ed0c9217ec0b288310a2241e4242924b048a02648ee8293006204c40d940b5801a1794015400d8056000400386eb0dae334c00680b70d5602e405a846f0676146a05cc737134502d6003802b0002334c05b8cf51aae054c6b180370bf2003421783eb089e185437586d71aaa03cc11980b90c5a1cd43cb8d651a06146c20e8cab067216440a18d5123160c240b08d5300961ec486687d5016a002c09541619aae3554a6882c3076a356a0a1c65b0dda192436b81ef061a0c8c14a8b211bf22c7a05ccd571aaa358c67a81530bf210bc1f5804f0086196432485fb047e09146a98d5119de02e46b28505090a0264018810902564a6c3ed40b9809635540798cf5006e156c20e8d03067222d205bc5f9001a10bc1f5804f0086196432485fb0a1614446b280b71ac6121420e80f5013200c40848113025e04c468b90792316053c111823f049235446a98d55007203cc8df40b78d5200360a186af085603ec0f8846f0172354437586d70fee02dc67a851b098a003205bc1f119563554075865b0c9202e414a87f71ad6034c6b08415009a17e421583eb089e11bc6b380fb1aa208c4021850b1062359405b8d351aae06540b38e5f1f9e053c6d48d17168a16140e38d688287152c0a18d63009e010c2fd85f902c203b465580990062044c8bc8143009e142c288921101f220c432d86ed048e3f6c2118da90bd216ec0e580231ab60e140fcc39d0605058605c8d512422354c07c81430a1635944188d6b1ac6107c1188039009e010c2fd85f902c232ac04c80310212044c68b814f237d05866a9804b0a1635946b58d63083e3544118803902c241d444181f925be355a0fccd6b1aa2354c01c816103ce091c7ed8423251a35820b0c50b1aca056c6ab82471fb6108c6d483e91a6a14446b3845d032a2b4a0a1cd6b1ac6107c67a8143195603b42a5816102a605546ab943d1ac9058605c8d512422354c0258d6b046200e402187b10faa05848c48d3482c348446a9804f0bf617e40508dc10062345c08491be828733d432886490286054c0aa8d571aca50f435a4143809e17e42fd8043013200c408480f519ea358c6b580b91aa208c437586ed0dae159c0798d552422354c0f38143053a0af42de8dc11a6a22e432f8161024e1f4c3ec87bb101240240fc8d6104de108c30c922b226905861848cef1ab2091c0b0828706ce1e5c1c8465f83264b346b345bda4221b7c376834a8287484402785f90bf6010c04c80310dbe1bac376909b028604840df834a8287194432c81c702864e522b3c32f1ad602e46a882310072358c20f85670ca621d422784ca8acf1bac2fc86d7009a01246b08d170846186440140b99ad602e42a594bd1ab1153628883208a97194432486b489cb11e419740b9809e010c37585f9085611bc07d83eb0172090c913808b02de501a05cc0d31ac210540f88cab006a17ec6ab80b904de080c10582391aaa0c246a980eb1ab20c7467a84c502a604b43ea93048173355c11b80d31ac2105402685f908560fac22781f1195602dc2858cf5064213140a98d5501d6397a05bc5f908560fac22781f1195611bc6b386eb0dae359428d88311a6a065404880b70f82436496f402b800200ac6b6400d8a1633d42fc83eb089e32ac02184e50fb21f0c40480b9016e03ac0068d55200e50f46ab44e599ea013c32d8649232e4aac68b8d570c32058c7418fcf1b522a1a254c31d23150cee0f8842b0d5a0ce46558d5501d617e41f5844f0a1645bc67a8d57098a054c05c87c10fae04b4184918b19dd0ce62fd826f28f21fda13ec5f9085e537a069c4a51e51033e21194de8057001c66f80430cb21bac37686490bf617e4015850b0a0a306c2428ced009e02640d681a7228d02a6328864906761ada015c6510c9200ac21786b0805717e41f5859d0bce)) (q (ReplayFast.packedGroup 6 0x3d44707804d006a4912006ce0f009a0004003802b08de386c07881591ea2144468780370019033e003802b08de3d4400085f906720d1c06783211c4a386c66380f10a2211e468783eb006e108c707804d001b14543d8800d0faa348c4138d4e8643001c0158347019e000419c846f1ea217e428883211b92371c6598cfd01e211e401b83eb0846371402685150f6214b43ea8d1f104e348c69e4321800e00ac237851106420d1c067800106723d4427284c48a9b043493544c58056001c288846f0002131407881910b3a0cbc65f43218ca2192405b83210d691396003802b068e033c36f86d70e8611bc2c880010ca2192402384e50e52291452a859d0b3e274c53486b10f2a19a437d8023076e1d6a272ccc109ca3392262c02b0002001c3d8806b0faa219c96f8d091982209c6a18d48868f0d1c11a8237046236942a68d74868f373c119822f1b6e15346c340cf800203a401a86df0dae1d0c19c8007005611bc7a885fb019e38946e782b10a220d1c68783b71d2e0d446f9812d056e1f64a208d9e8563000400381970a22343a067c02b0002001c06782b1032e144467e42b1800e00ac23780cf1b92000407480350dbe1b5c3a183391ea20d0c6e2804d068e14548f885290b8a3732067c0010672001c015846f1ea20ac406785111a11033e00080e9006a001c2fc8729019e14443db804d1a090ac600080e9006a1b7c36b87430672001c015846f1ea2065c1a182b10e520d1e49a87b685630ac470443438bf2033a158c2370002065c07480350bf601348d287b10f821f548d9812d2556002c1848d81106602c2109c0070a2200ae109802a84130d1c083c1c506850366328865b0bf608f41108fcf0656041c850402b805600040ec80070cb219242fc848507d610bc06c82091c4a3884660845d0336494c2f8879d15a9082600080d9000e17e4324802b0cb212141f58423085e10340448c1b02b20ac42b1888310c6131443180f10996082401a845d1c16013483a82370462372c9278d82841317ec65e804d04121eea262c00101e2001c2fc86490cb212141f5842f081a38b426284ca856300040ac80d9000e17e4324802b0cb212141f58423085e103404480751836010c15886931c5a383c2628ad307ea46f2158c6490cb2121436f86d7056208dc11882c30afe1d0c6e5819b08ba494c56a457fa49e35c46be852d06623462161ccad249e32ca158c6490cb212142bf85fb056200d4161820984120c7465a457f809a47ec7058cbd1006016c0cd870512690ac60ac80f120ea1ec43ff8883219a15ac39382b1043249a48ad857e9007382c65e819b08ba494a158c8311006382c65e82b119c1200e0ec852d0bd206f46538d2b199e0ac60cd833a81b3001c2fc86490056196424283eb084610bc2068075183600040218e171c2a32fc70d8e0702b200d40cd80e9009a03643e785150a5a14a41588d271c3206f476947cf846e08c46e3924f1afd0ac629685291a4e071c70c40d9822a044c06c8d468057000400381f1005603c407781911b5e02ee04c80bf1bb900ae37586d70056146a03fc07f1a96062c685407f831e066467940719c2e0664683402b8176001c0f880010ca2196401588311a4616fc02a8dd924a212d4227807119d6003413689e480e3015469185671ea201c4022885310ce132c70a8e071a4e14b42b14045808a01fc30b861f11fa01aa03fc045147e23fc311806a80e3015469185671ea201c442988670ad638546728e09091e130a038c65100a601147a886490d6a348c2b385fb050a4c7c6b8806b007235da015c071000e02ec03f802b00020c641588d3f031e3782158c64900560c643758659000e07c405d8f510002010c32886b5048e03fc69f82b102b2159c70a8e2100a204bc7ed94070132108c67284b51c12123c4218adc85631944324800703e21ad407f82470632493c1588cdd009e0cbc1f48fda825f0144527402b817604bc3e780010672001c0f88f510ca21bb432485fb0dae1ad4142831f017e0a1c04c9367089e00ac40188088f9f04bc05d800703e2000402186510dda19242fd86d70d6a0a1418f80bf050e007c9b38693089e15fc015818f1c2e2354710412f817601c4003807f826a00940f880430ca2196c32485fb0d6a01fc05f828515260fa4940407f804a008432886490d6a2a4c07f82e5011501c600381f101763d4402186eb0bf617e436b8087010a01c403f814707d6501c28d812f089e016c7f4922f041200c404c87cf1006353c404c2b119d5200e7a8800100560ac46718ce519b61ca446a402b9a92351c01588d48f9f00040ec800700863f942bf87cf031e352469b8d7b1a291f3e7108d831af634aa2bfc02b031e489205dc0070dbe10bc68180bb010a059c316879d1be902ee2fc8007085e0fac00081d90f9e02ea07ac41d098642f42b140bb800203d42fc8007085e0fac22781f10176381c2bf824b04921fde6e283bb1b5902ee003842f1a0600040f881d90176200c0ec8073049609242df91ec817703d400085f9000e10bc1f5844f1a0607c40ec80bb031e385c2bf824b04923a322bfc62d0e4e235205dc173000217e4003842f07d6113c0f880430bf615fc404862d0e4e1fdc0288113017641e2404c24b0492201e6e383bb1b5d15fe209800102b217e4003842f07d6113c2bf84ca81eb) (q (ReplayFast.packedGroup 6 0x10440388dc7255635fa0b0c02b000e000c28280011c1635f46e28199255502e605b80010022001c00185050a16306c22788750172132c20887f6817300040088806816f004400080f101de36ba041c0010022001c00185050a16306c227848b010621d426088068107000c32c86510106172c25840838fae192400380030a0a142c60d8659090a00040158151085a010c3288f770a7e186429184b7013240540848129247200040158151233100ae00380030056019e2b68f768057001c001850b00023414015801119f6192432883bb19fa344405c86b48057000400880070006142c67d802b1a1e45bc1dd8cfc8057001c001850b0a0a306c0338cfd09c600aa033c011000e000c2858cfb07760002015c011000e000c2858cfb03e2329400085051d3610b4021865b0c9205bc7e78cf90c1a00ac666804f215e3a0c1218cf704e22a1a015c0070006142c216816f00863f3c67c860d194a00042828e9b002233ec60d844f0ca2196c06392ed05460b2c3e0897b1022022c804824303ce33da008c00700061924282850b1836196400884e109090046015931f01fe17ec142800703e2000c285842d0002010c37586ed002203c40c88d071afe351c0278099242250f441390151b2e371c3ed8121061a058c0458249233a386a008c02b263e001c0f88011000614142858c1b089e00040338d0719e6020c66680b70fa21f1c42987f903be01a426186e9091e341205bc0070006142c95491591fc63412041c5fb050a001c001850b00ce33dc0f88d0700564c7c05b8011085a000402186eb0dda013c04c9211287a405467c8cfd0242012c11281570c32491c6824067800e0044000804300ce013c04c92d52029019e015931f01fe17ec142800703e20044001842d0002010c0338565040e020c0678d150bf60a1400380030a1603fc021842d0aca00ac98f920f03e2351c37686d70646194432c81630c32022c25a8249047634e46a28d4f091e2eca067c10d0305020e0008151000e000c2168cdb19a2338c66a8ccf045e1864670804d08220d1a033c00102a2014402a8083019e001c00185050a16306c22780011a4a333c2088160805703fc00381f10022000c2168001008600ac033943d0aca06440288d21040f0004067c10b0305020e0008191000e000c2828e172512349a03fc41520e9019e00380030056004400081510bf60a142859279025a1f5c0f88ddd23720002015c0070006142c67f4011800e000c282850b00023a6c008931f19fe001c0018505000206646f04011800e000c282850b00fe0002001c007005609f42fd800304460044712800d046a08ac6d88d99050a020c11040118426000c11180cf000e00ac2378f510ca2196c32485fb0bf20044118806708f20fac2118245065608841988297244e081c142831726b90a5e67b8d191afa042c65d42458bf649241428d7080cf000c008822b0426033c00080670426000c0088231019e088c11a829700c60cc412242978cb619242fd8d73052e489a122c5fb04420a74908808319ee32b468c8cd528863e8c93840838bf6081ca5e911280cf019c03182230bf633e46578d71032e489c103830904de46448b240118426000c067802b1a1e004491383171bc900460318001000e35c41228d87053a08b41988db71a5e48449388ceb0fca0a6c3e68d4f2886350c663400d9c4a08c46c04003800e00ac28880031a12000493680cf05620114003802b08de38540788f51068e35240068d43198100360018001000e00ac237926d1a12385407882b1006e389470491a50ffa065c0ef4003819e001c015846f1ea20ac4022800102b20d34001844f0a22003400882c30ca614543fe80831a0a329467885291a1a06f426f81de810701140ac834d05861edc3d887d50a2a0d1c0ac83210106065c65e852d0a52329c0de8cc481071c9c328864901050c8639386510c9232a426f8083825a1ad418494e0802300ac003846f1ea2033c15885f90006113c288800d06420fac0418045000205646a1832f018202340088037068e194c6a28cd10f964a8a008cd0519e63334247801125510c86022800102b2001c23783fd1a0e00dc28a400d800e11bc0008191065e4952001c007005611bc00083390056001c2378f51019e00341588003008a00040ac834d09ca153416184c50f624334190856b0a2234122b5c46f0a22341c679848f091a33340e08d0c898b01140008159069a0b0c035885309891536003846f0a2211e46838d05091e0cbc66644e58056001c2378f51019e0ac4022800102b200dc03588530a2a132c1fe44c5800e11bc65f8cbd256e33142e28cc8868749ec0594321831a4b2a161c037007200d41618ca4808b152c19891fa800700040ac800708de010c190834307fa130c43a88530fae43642b58045000614446828037104e01ac6a2804723f637046704003909a469400183f90c2e16744e343fd80020564003846f1c0e0134294852d1c32349c0de8d47068e14446834347831615321a1c00708de000419cc0df0322495404c92cc864305642b1887d10ba0c8407880ef0322381c6d783fd242238c2190c563110603d48f08e068563001c1a1802a801b00040ac8007005611bc2fc8e1b01e2003479484231eee122c1f58523089e03d2006c00102b2001c015846f001a331c1588e1b01e2) (ReplayFast.packedGroup 6 0x37c01280571aaa03946698001005635841e580c1089e018403280a480af009405f8d58808b000c69a8007007a037c2fd806f19a603940498d55050a1ab46a8810900ae01541ab8425008a0172084c5fb00de0adc0e640578002000c6b083cb1ad6015c031803b1aa636a40f380150f46213c40791c30192085205bc007000600041ee85fb016e358c08492c500de014c02a8cd301ca355414286ad14da36a451f41098002000c00380b71ac611d408a80b987ba1eca05bc00301ce03cc6698d55037e16f2052c3df236e2142038cd6301ce03cc6698d550132484403782851aa604846a880a500e235aa037c03d0bf617e46e1405d8dbe1bac05b8554800f001c07580e101da000c00083dd0cb2192402e80b900de17841ab85d30b92345c6698d551ac2359c6b486ad242214c422f8da9090e3082037c0ed000601ba05cc06f0dbe1bac2f085c919a600ac2ac406f9ac6178c70e405d800e03b400186df0dd601742aa85530b62020c6f78d6280bb001c07580e1000600041ee86eb0dae02e4037813902c201740848d1682c300046b28ce51b62173c2ed86ad24222664710915108be308209cc00107ba196432484870bb617646b6405d81d60384001806100ca000409c8cd31aaa35843569211079614b46d4805d07f504e600083dd0dd61b5c084c5db0a2d01be00380eb01c203b40018d6319c601bc6d740bb80020f7490e40b9800e0384076806500020f7437585f90dae0d5c2058d2719c638542578e1901b204246a34007800632ac0038cbd017232fc07380bb194502e62f080b88177001c65e80bb000632ac03281390bc6332209cc00107ba331465386eb0dae330406c8ca9021320c428e40d98a5604aa05dc003195600041ee86eb0dae14fc2e3851681730d5c05bc42523e5001e0038003195600041ee86eb0dae02d42eb851e816b49cc0004007994e000c65580070a6214b405b8cc4800f00041e58ca7016a32fc0738ca3106232a408780b9198a123400340b9800632ac03080010b8e330c98480b78b9a330205ac0031956176c00083dd0dd61b5c008c5e10a2d000e032800101d2038c001801124aa328c3569211198e32bc0158cbd0796183405a8ca7016e32a408780b907f612e490140b9805632f4298852d198a172466040b7800200ac65e83cb106207046528cc50a624b4c45640b581d2004400192550d5a331c0718ca3242232bc0158cbd0c1a02dc0278dc1016902de0008041016e28f205ac01101d202d465a40b78bfa32b205ac0b5007e04bc00880e90006038c6519211195e49543568cc7005632f43068001297a32b42fe81c50dbe194432d86ed19720e1418181c701ae1e2c7018b96816b03a40088ca90006038c6519211195e49543568cc7005632f4306804f000232d4a5e8cad0bfa02d451e8141202902d600880e90006038c6519211195e32b40f3800124aa1ab46638ca5021a062c0158cbd0c1a0f2c02b80650076023400a87a5109e1fc40e391c307f605fc2d28cc48023000c078801101760642038c34b049200f436f86eb0bf20af405a81cb259e3f240b485528023038c00880030d5e33b2003c06100ca001a022c56522f100ae25280828023004436b847500020f7402785bf0dd6147a008c04f007a026480a800324221ab42fd828500ae037c37680110056037414e88b900e2020c0a081090002345468c8d1b1a4a41c40f383cb20120c0c022880e810717e4980407180061ab4038402b80061ab401580718d5e38e2015c5fb00060a14008848b094e1294015921100021b7c328865b0dda34e469b8d151a8a470c0f381c50c1a21943c583851a820c0c409802307424022015c5fb00060a143568099009e00f480a81090022122c25384a50056484404181c500e1020e0008d1920e2496c2fe9235190101c604c804f007a405425381d902820742022c0010076079c2fe87a302fa3202015c6ed0006484402b80010076196c6ce8d851a9a34b47068e3303ce0f2c2fe860d2386320442f81c50f460e140be8c008023000c04c804f007a405405f81092422018403280df0002004406e848b094e12940158d9d1b2a0f2c2988007800e04ea015c10900c204e400180650fca21846ed800107960fdc8e185310d5a38ca008c099009e00f480a80110212018409c401180060a7404c80bf242217ec14280630fce204c6c892eb1aed001e3f2886107ed000e07780f11bae197c6d780990006496c6d9400381de197c6eb804f0b2203c46d780df000604dc04c81d900020f7437586490dae147c28b85bf065e17248e781d1075e0372001c04f007a026480a800107ba1bac36b8d1d0246497428f40018002001c001850b0a0a01c40f88e9b0022197c0158c1b089e01143ea8083232e32c405c8ca707720cb465c4045800200ac0a88007000601c40f880110cbe081c05b8615006e10b4021816102de036492480450f6210542ef8e10840f01c400380030a0a142ca678c1a82c301c4001800103b200442ef8a9e817300440008cb1077632ca05bc00100e200440ec80b711a602dc00080111d2d02de001807122de177c71c4083a19a1f541a140718ca2192400886b50006001c038873b134501c605b80010056054401b8011000e000c282842d0a16194432486b70e6a4d143168073044608fc0418f290a9602e43eb865302c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c161d1d512de099c4ba422f803a0b0c117896913160e7c4e486670dfa00744b48689234626948558717052e270a17dc01d21750b0e161801d045e25a44e4894f073e1bec33380a5070e455c4d242cb84ae5252161c2c3003a0b2c17c91b1069a08bc4b489c905ae0e7c40b42cb859608bc4d242cb8cde094ca4b801d007a010c4b48d01275a221c343896a85870b0c117898a85870074161822f12d10b0e37e822f261a272215ec6151baa390a14bc01d1d3907c633a8677129d0586856877e816f19cc0b0405d80863c543b28f08803b0af400e805d11e61ea414b801d1491017603d807900ee01f402e81f1210a296200ec2c3003a02da161c01d052e01ec03c807700fa01740f888e11ee642142978958803b0074021803f0ade180403d807900ee01f402e81f1007a0b2c8428a09132a1c5c78886fd0ef227b49d689cd1f6e0b0a165c01d0c0223cc3d48eef0eba2642161c1f10d0228aa15ec01d0b3e20da158c0490f790a5e00e81f1007e010c2b788370b2216742cf90df1466284c4ec843d20d21a0452c417d8e0615e43ce873c816f14bc4aa401d857a007405b82b123ce29240fb870b04de05f401e8041127606461cb8e4e816f0a5c0f880b7003a1c2c37986d902fa0af433883bd11c23ecc16181910ada230a161c9a9131e0ade1ce91d0852f007438586db057a09bc8f3839707523f9a00ec1f1016e1c3c0be82c3052e007437a82b70b26524c8b388e7112e0644396834d06a20bfc8d8898c832307c437a870f00f201dc03d807d00ba064215bc0b7003a1bd415e82b7218906462c98fb7217e4fc44d3401d8586479c0be81f11466284c2d384ed003a26cca3e93fb127500768f38a33058605f421e8a1309da07c42d3801d00fa44f40b9858f0f5623e478889f30b72064215bc297057a07c405b870f007e010c47488e70f6a225c395872d0ab60d3428e86ef2362263c8438a22852f0b0c05b8297056e288a14bd1e703e202dc0be82cb0b4e3ee414b42cb816e281430b8a08858700fc02184f30ada147215ed1e7016e05f40f882bd0a5e257c2c9916723aa254215ec52f12a502de0be81f10e9a00fc02180b70b22167c5178a67087a409433689ef057a2834279856d0b62147452986d30de617d4340875b0a9e524c1cc83ed11d2423c44e93b5049a0bea15ec71709da169c85f86fb148502de52180b723ce299a05bc17d016e28340f886fb04ce28ba10ac43d0b2641a20bec17d045e27420bec17d045e27220bec22f0dee07c438782bd0ab615b40be88d111c21cbc1a6852f23ce253c4ec866b0ec63bbc2c88215131505f60f88f7302fa42144e642bd8dee00fc02185190b22167c4e289d922ce199c3b189c3204623a427989bd211e14742d886d3139a517c2a742b78c2e28aa05cc34d01710ac6385870713390a5e524861714b1084e3888a5e83e3084c0f8870b0e0e26845388297056227742c98a368563164443541f1842607c414dc9dd045f167443541f1842607c48f38a7083e3084c5268a37087a08bc53586f700f201dc01f804300f601f42c9829700ba07c41a6947f1f6e239c4708a1b112e415427985870a3a1b1c9c94297842608bc5268a61221223a43da9083210d08be109822f146d09f62f990e2845f084c021803f0ade286c27688370e8e16442ce859f0dde250c4ee8a71045e1eac4759120845f084c9fd936b285626e2112c5d50a39084e10983b10b8a2302109c2130761085601f80430e1646c4377851e842700fc02185190b962302103c6d30dc2147a0f8c9a105ee45520f3c0db26324d0a0e6c395014902e617b91b080bb017404580b923aa00742d18190839728142d38a228323036c203869a82fb270c2d389c4821317cc45d88151d3d02e602e808b007e168c05c814527fd02e60be805d0116168c1d880b9021105f602e808b0b460ec48ea80b9146d05863cb943e82732084843410993fa16ac4f340b98172169c2d289f68173286c2d489e0816f00fc021856d0a31029638582f7064901762d183b1009e015402e80a513f23ed41d7806e814b01542d183b100ba014c1d78ffd143e169451c407180a6014437786e1069501be029804f0cc21954168405d80ba01bc03889e50b4e27a2038c5ab0b522802037c05500a601442d187250ab21bbc1d7834a80bb0154029804f0b461a5c98c83af05a10116211941880570614183912a802f00d40239232802313fc28686f0800f000c00b8d1700020f7437586d70022005c00380031a2e00041ee86590c92349c0738ccf065e11fc2ee8d30802f00041ee86eb0dae00ac00b80118bb6004200bc017008a015e05c8000808b005c015800107ba1bac36b85d70a39005e0158007002e192432c800107ba037c0228025209e0302022c16500020f7432c86ed0c9217ec36b806f026a01c4142831f050e413c9b340178056001c32d86ed002e06a404d8115255a0df40c440178056059400380df00020f7436f86510cb21bac2fc86d7008a01bc02b8071048e005c28b85c7096e154c205899900ba02940738e14802f00041ee86590c92141c2bb847f002e0302052cce50bc633b2038d26319b2039c6d7405d80ca04aa02bccd101ce351a022c0df000e009406086490cb200041ee904e8057001c00180df00021b7c37586ed0bf602dc0388003000e02dc69a810f008a) (ReplayFast.packedGroup 6 0x7c48f3821307260a42109c01b003a25940f889890736479c4ce86f500f201dc01f807b00fa391c4a5839105ae4deca3482731d4507c600d805d23ea2682036c01b00ba268439191e700362674036899700ba268434687950b663d3c90b898d0b46263c7dc898a80db479c00d806d003a259402e89a10f2200cc33b8e4712960b5c791406d80ba006c4d0801d12ca479c0208043132201b44cb8791006619dc723894b05ae518a036c01b1322185c4ca401b80ba01e403b807b00fa01b400d81f1210642c20fbc4ed0b1907c602e8a6b149a479c02e8a7106a21bf43ae88e7112e084c396401b80da01ec03c836703e207dc00d801d044225f45218667052e26c41cd91a2852f1c8c1d386e683ef01ec03e862d03ee0d4402080430f2a35ba0fbc1f706a21bf43a5868d007e00f402080430f2a16cc90b8ee71e5e374472b8ea9140a2724185871308b63dac22f8f3111ce3ccc44b90e10ba6170c7bc85251e6907de03d807d0c5907c68f38a4900da479c5338351003a260403d807906ce07c44af867723ea26cc3ca81f71c3e0b4c68941f780da479c533801d130247d44d9929d107618540fb85b3142507de44b86f906a24dfa0f8c01d008209bc16b81f71c8e3b82036d1e700ba00740368a71130229243c883ab006619dc4af87af074e26ca036d1e7003a01b40c88791075600cc33a81f1139225a43d783a71349064602e829a80db19b438191e700ba007438f806d130a25dc3c883ab00661e141cc867712ce252417691d103ee3ecc45e406d80da054e3c88e2880db1c7c8f3805d00f201dc036807b00fa42c40be879d0c2a471c249867712c104b63b4867b071d042617f834a817b19ac08440b98742095c4cf40a585da45ca02ec0bd052e064415e812d0e1e01744ce80b911ad017614b839f0d1202f4096870f278e23dc411908d11f61eb44798f91057a09bc00e8e4705ae00fc01e805d132202941c4892513560f0c0a988a501c62a74722405d852e0e7c05e812d0e1e4f1c47b85f30cd63dfc339824f05ae23ec3d688190e4e0af4137801d1c8e01e403b803f00f601f41e1827900ba3a8c0528273832e242202ec03f0082010c03d807d02a60174a31862d1e45017621c803d00861d94243891308ae115402e4153832e066c7528ea6825b0af414b80bd073e093c0c882c3278e23dc47988fb10323e443d682cb025a290c4cb80a5071224cc4d8923f114904b60c88297057a0e7c05e868905ae0b0c9e388f710460b2c84688fb0f5a09bc00e8e47007e00f402080430f2e3b8c7538f171caa36e446b83c304e603840478153032e3dfc22a80b30f821f5c09642cb903a299a161c715057a294c3008994857b02f414b82d703224f3415e871514b2294c137801d1c8e01043cb8ee303ee28f215ec297017a4f34137801d1c8e0b5c1cf819111ae4f1c47b88fb10321eb49a483c31492290c3cb82fb124902f614b8191057a0b0c05e8673014a0c1c165829124ce0b4c13089b113121c3c1cf8351215a4f1a165c2bd052e0b0c05289551296256c38782ca860f0af414b82c3014a0c1c4a5895b05da1c3c8b9430783220a5c15e82c3017a19cc148803d00821a540528043060e26444cb870f278e23dc18f86af0906262ca06843d131d0c7e15e829703220b0c91080bc860f0b4c14b82c305da344c1a891730e2a294a05ec95f14ce0a4433b82d324ce0294130899d017a26ca161c2bd03220b0c4af867724ce0c1c13089b2860f0b0c0c8881d052e064417691730e2a2962161c6730e020b0a15ec19123ce257c33b82bd1b1e299a15ec677052e064401e80410e1e0af44d98261070e0a544ce839f278e0b4c1a890ac857b1c3c14b8689032200fc01e80410742095c8b9877b22f64f0436182eb05da2344479899d1f2246c41b88a4912760d341df83c10e5a0b6c0c68a9d05790bee01f81d90776394c1868ea685970d449e388f5112e1e4c4ac42c38f2e1daa14bc191003a479c4c0427b87420b2a117c71720d907361309012839719b42f981f703963e1c0e6910911d22064183889c839b114c22f88db0c89072e33688a31156221445d881b11ce09ec22b91088323073417d822f003a072c4b2894912ee07dc00e89490eb200f402081911209072e17d81cd06420b0c11781cb052e2544133895283970734190822f0cda00fc021831f03961c3c38b8a430ade28120e5c689240a47540e5431f849e1a24117874d00f201dc03d807d0eba23c447487b5063e02bc22a8f8712110c7e3ae88e9103208bc12786890e9a23c421e866d04f607dc4c742c3845e19b416188e3129a26ac2f986890cda1d3412783bd116623a44c487b5103222740fb8f87060f115413d42c38e9a00744b2894912ee259c1838eef0be60bb447393f121c1073617d82c30eb20732161c22f003a0c7c4bb86fb05850c7e17c91b1069a08bc18f8955124a235c05786bd26f50c7e1cf82f923620d343af881705ae256217dc03f00820bec385831f070e3e9218fc2fb045e19b400e831f12ce26ac344839f0df642ac387860113610c7e117866d003a34041658977120a425c0bd897485f70c8418f868905f619dc117866d0eb242ac387871723aa363c50643218df61bf44c8431f85f608bc336801d12ca1bf44544307803a00fc021870f0e2e25f42b7896e85f708bc17d86fb003a)) (q (ReplayFast.packedGroup 6 0x238447688231ee61eb439d913d170a1a24a3482d70efe076410493e08e771af48ea87150e2e2cf486288e910461c3438781ef0e760e943ac862b0d8e05cc6348aed072e11e42d485f722d61dcc6238c21041e4da41568b848e7747541d282ff0c5623bc1bf8ff126c64c9c0c28b85167a1cec576946926f604d40cb8eaa8dcf1c3c38b87150c561c040f7876d06ee3d4a0f7c7170e2a47541cf81ef227a2e120f7c7150e2e1c3c315874323aa2bb438682ff0e0215349068c690e8a41343ba86c90d7a1b1c1cf8b8526c607bc1c486e68e8b16547ce8c2083df05cc1cc89b50b12222c41684c504c6087c0f788cb291d1d0e3ba87170e2a475463b839f170a44f40b98c6915da11e635e86c70b2e11e239dc65b074e0be44da85248dd31d84228862f0d7a41b2373d1d517790eb61d68786875703849c883aa8d2b0e848994693887a16542c3436f8d9e0dba33dc681270118ae8ea8c748c1305ec2cb8fa68bef10f4a498593242915ce0bd859708cf4e24848805d11da1ba2104c0c7077e0aac1a6820f04110f6e3a793f685d313141ed4213887a41a2019c03308ce182433d879d04261a0c34a86150bee485c346873b0e2a16a499c88f70f6a0ba4836892285d300e401d86670d25084e3ce8213007200ec0a9873b0e2a1a042b989231222245c33386fb1b4651742c882e9121915ce3ce86e720da271c4f585a30b4e138434794311fb20f54501862b0ae612ba39dc0390076250452585971b451a5634a86e702a6292a34ac0390e2a16a499c88f70f6a18147f789228bef084c4e386670d2a228c7b985f70272276c4e086ff8d0222fa351c5970ec1182e1b18fda8c1300cc3738a2089f30e7480588f31f221ea422886c311c9119e0198a2d1262165c52086670d46437a109c66d0b26084c2334033a3ce29942bc8032806f19dc3ce84db0b6e332a019ca650066257401c80370f3a291c335871f223a40f44cd834d0dfe20bc305403389f219ec518803314de1a0438a8901007200ec3ce84db0cee332c45b8a470c2a16dc16f897f073e1cec50885a70f0223dc3da86090dfe44744cd473b8e061c742d88e3720ad1cd63a2936f0d7513e627c87238e3e05f238dc5b50535181ea228a5a89f3291c30a89f10cf6181c4518877119e284438e85b5028a13e4214932a8c0f185448080390076181c33489d70f3a18ac31484e10b3a17c4383c1e103c6022a379c8cf20323c4227cc5b5028a13e2233c035007610f42c984668cf719ec8f38a568c1700e401d86ff0c150afe2cf82be8ddf165c3b08feb285d1ba636084508dcf199c3ae86a39f7a1a52109c869042519ee514867b007600e46d18a3a8d2b00e401d86938df6182a33dc597125504be075822721a63ffa00dc01b025d197e00d90ae8c8b006c6e04619803634ca300c01b14c516f600d87a08b6f006c7b2457f803642522b5c01b2849159600d910a8ab3006c76c4555803641722a6c01b2231137600d84dc8a7f006c86e42fd80360bf2297c01b1f75149600d90ca8a0b006c73e44fd80364072272c01b1c7d138e00d8d5e89bf006c45344d1803640da223c01b088d131600d90488983006c7e744af80363f22018c01b0061022e00d808a895b1a2420a44a78af21e7488e44939fee40649e940a78036029a23ccfcb0b1111d60f08e1288df053c296848f01e90bce01c82f283971d2c0e5445781d2242a22ac5a51f3d114e3a588f0885b00e4a3744158e2e4a3a1fec74f28990fde3ab90f286eb1a241ba43d5888613421d9c69709590ec62ca943a8013052400443ab81c2510a1d3c70b21dd0e46385914a871f19d48ff42f385da0bca1abc74b27390d1e3a7939a868700ec94c43398db213f2093c01b086a0924864401da7224a82004c10b024d001622d80090f8202cc002800f00390cae0a4810b0a620b2c92143259da20edc79343238e2e4cfa190c38926c500462a08010863f05640ab872e85d350c44bc8249099e19d43478443276e11fc07f83dd000240c482f82e886171c2c191430780362b0a0d9c0e303650bee01e8b0d191e165461e403d807a16642c98af885971f3443080cd001e0fda161c85901820a2c04e42bd8e4a1b843698f770812109c28b429b89e61c743df42978c1e200424b429181b61a5c72442738e1e1c5464441918e06146a09cc71d0e0626ba03ec6ff04a604e445883b5103d01ee014802d031101e603c8ed7076a3b3203cc3bb1e5901de07d919a80db053c09d405d907e42443d588ed0b1a18d43b0404387461a4413282c880830f54967403f80360144702403d95aa165c616401d8076116c20b90668037006c39183b3003701b40c8866d00ba00744c2801b13720e6c03c807700f601f485886fb128616647d4817b146d006e036874b00361c2c02e801d00f201dc01f803d0082010c03d807d1f4a0e1c8fa898512c2250c337824f146e165c13989dd216217cc37d876311d24e6c9d689f684e7006c385803f00823e9402e91f5128601b451b8597070e258400e898526e620644749120842723a43b041f18f2a38a2036d1e700ba29c43ca91e700ba38a453840338e3616da00dc06d23ce006c4ce874b003a259402e89a1008607c44cb8791132200cc4ca86fb0cea19dc35186851316252c12782d726f623c422a8f1683e301b40f886ab0036017471489a083e3) (ReplayFast.packedGroup 6 0x1314906464d8c9a195435845258df651d2119c84f10a221b2114c22904663bda1c2c525070925be36b86ed0dd61dca038c07109c5259e4b78967265d25be347841b096d10be21787988e671ccc39886f092d7193c32b86b492d34f747854209841248a48ac41ff83fe07b228fc08f0a3d259e21484b292cb042c8744961a1ae45624afc19b1da121660808859218e1b8a482c43f243d1b8629689048a2f1b8428b495d820246124adc70b2325256616787f892af50cc54947fd8ffa1fe2486c66f12191d1637a90fa8e431c3c390872c8d734fd438786b90ef109f63a8827c86cb19bc3a2436386ca0d8a4aac6d90dc21cf24a9c5b70e79182e3058fe88f1708c43c549518df648124a7c43f111322249fc469da6da070c86840d59dbe0352331c69d0cc525365d083a11815252e33b903a9293193432a86b69287492c0618859013e12da312c39f0c4a4f1a4a0c00108be116465f40a98ca2192405486b08d4b1c3c1ce82ed28123de20b7c16f2101198e3528662890319d4240493b809e01542594935887a4aca499c2e105c6022a498c39512570b94173808a924b07541bb81ce922f19d49e1448189021ada1fed0df0cce0ff4474436386c6022a463d02108a2238482a8f73118d244e21c945692233e4c34a490d8cce1562485cd89147d242672d82a1054a39ea00ec09300390fee1e5840f07f5065e0cb8ea6920b22b416587e492031fe43fd87df219a4ad409d48ff821e480a47ec6f5215523c607181de800b03b4002401d81e20072472c74f275d204633388108913052424448e38d1e3f62322c04f0c89236e0249236852f1a0c14b48d580a243b244ac18f031a330a03cc079112a3c3a300c6590ca212da1bcc75706f21804378420981260822469c0f10305232e33081ed09a122e645c8f631cd6116c7ad48c3873e0e745b043b5876a3c1479583b91d951e5e461879715ba16ac57448c395e62bf42d28ae6917b4d6445e85a90b4e312245ecc530b5631aa45cc8b91cce116473448b988ba117c7ac46478c8e193c16448b580a2073a29bc7170ef240e429b447988f23e62421c09b1085229e4538f5c90d721ac76447db8fb63a547b048b381ce03cc74048b1a30a073a455c59d0bd922a607580ed1e350fae01683ea825b04b41c948a7892a3a4a0cbc1971ca9228e0c58eba9127224c79148959d920edc78348939dee183478c476d8e021db2443c28726cd2216a318f2290ef41dc0bf486d87020e52435cea703163ae2432c66109610ae615c83408cf3110c33c848490c30be4a1a44878c92196423f43e78c9219642434289888e0f9c174427f851209fa42fc26d19d50d0e0ab834290bb49a46ac4851863a0a52427cef320c60e4a14cc6490cb60a62145c2810516198a421c115031120ee97980c0906f117498e4835884e1022419c6f50df61bf45e7482f8ffa1f4a1dac82f076a0eec76a482f9e1a0edc763482184a647a240fc64d27310ba61748030903b193ca32441b896611242034039807217f420d902e9037014c11d808a902f06f475c47a1809e1e8208fc10f023d204e409881701da039c71e48179c9a0384739481381d203c40718e408b3716142cd473f8e3e1cfa1d5c14b075520463ae86fb22c1203e37a85f688470154211808a8a3f364c96343d78c96100c1eb851e80ff013403f480b812605fa404c675239d200e89b9196900300ec83347fd8fbe49c2113cef9044e3c1a3fbc23727410cae208848d0655131e0a784c68fe33a042478f188fb73d84248848d1d21001620b800487cf0f9c0184315862a3bfa3e8c4ed1fe650ba1fbc61907ed1f06223900e8f7f17ac2f3816b020a0c1a3dec253110d197e027865e801f166c44a889310aa1fac1ef800f02fd12d632c865109691eee23992d90052430a3d9c15921a90c8e17686fd06451ebe38590f48dd342d447086e88ad751f48134535a13a0f040a581590a69035606a856a8f4303e4045479980a608fc04544d389b2134c04547978b4e16a456d47918e3a429a3c5c5fd08364532384c4e11fbd15663848b25074a15623c3c70f0aad1dd638f835d207915662ac8b250e132a140f88b4f23ce2d343ba8b428ab31c243c38b4b0dea1be45a68b1f071215623c3d1e70e1246ac2538b1e8f031c7c3ce903c8e132a140f88b4f23ce2d348ea8b3b0f022d0a2acc1f1169e1c3c17f895726c63e3c1bf8b1502e61a241cf93c711f61eb43c3870b0e12156459d8b430b224f923c3c727150a2c7c1a88f25078248f477f92f91cb23aaa3c0c59728e90c2e30a8556847345ac11c830a8e7f1c2c1ae873e8eeb1e042d387748f0b095c1d083708f03165c3c087ab11d61ba23c0c17b0b2e21b43bad1d516751dce37885170ed70f740004759a3ae2232185c2f706ba0c2a03ec2ed00f9149e3898ffb112e445c30785270e551d16129917087ff0ffc1d7866109a2087c9a14743a16a238213ec2ed04f91cee10788c48e4b1c947bb470d8632016a373c09d25d118ae07692d08413043c0bf41ef8e1e1c5c38a862b23aa153450581ef18ee1c04906820908f3149480942098e2a1c5c387862b23aa07bc63b8aed18d21d143cc859f0dcd07be38b871523aa282c1d282ff0e1e18ac47781ef04c22bb41c28c6902e611e42d48037188d07be38a871723aa0e940f782ff0e1a1af459e90c511d2))) (q (q (ReplayFast.packedGroup 6 0x10fc50e8a1902f6165c348879d18fa1bd4897882511d22384434908f20aa3ecc2c686c70d9e13bc27883730c6e18f4129825b04b22d0400a82df280a216c1078c790c2618441f8848d0c2a185ca1b83e308c6309a191c59706460f3c20087ab11d6520c86f83ef225e32621f7c77507264f142ac43cf864613b40bd85970d220f3c63187130dea44bc41285f711d2239c4708c1d211e225c82a921703ee185462f863b08d6183a1e7c5970eea317c5dc871918b61bf4176863f21bd0c8e276817b0b2e017419185a50dde18dca40882486471e74276817b0b2e318c37a912f0bee238460e90550cea13842ce81f718be10e423f8c5b07ba0b8630b881080fb02e4637807d18ad072e2bc879d0d2219d427094210e1239d4170870680fb0f3c19183af0d221dd46468bcd07261a0c64393471692094c03e81cb0c2a485c61843cf8f3a0c8e1918c9086df23a44d5432382f226aa15cc3f511b102e605c859702eb05ec9f8839d00ba23747f5836e8173269c34383af01720ae40ba84a718d505d637a870f02ea517215cc39d27e22eec1c986fd05da3cfc368879d0e1e31aa05cc3af134e1a4405c83230eea27142cc82b928420b7c1ca892c86eb1c7c81e43238b561a443ce8f11138a23cc47d85990f521eb43ae82b9073a20e40c783c305a650dc30a86f319010ae678888f30f521d744e2803d265a0e745948c81113e124a05cc9a71e2223cc3d4875d06462f12035c06b0172303c5f98be916d6429438b82b9181621041a7c8f7211e300ca36830285732ff45f984ed0e2e0e7c9de859500e22f7a05cc06b01722e9463f8c65192626844489091271502e615c817b214a0d3c6258b89087e0dd405c434f8e2e0d3c4d087ab11f20e749e9434f9ef62dfa15cd0a518da31545c98717069e0ae438b8695191e23dc8478361990a51b464542b998aa1e7438b869511ee423c39f8615119e322a035c36100d60ae45ff8bf517d626bc60642b98572165c1e78be317e216a44e143cf8b2e51548b3949d17cd0d5e7fb82a922190ae6a2a8bed17ca1c5c2d589b10ef101ae03582b90b2e05ec1ab846717150d5e0bd859706ae50bc2d287ab1f8223ac897938b17450d5e2338b80857301ac64889ab18ae31bc0bcc8e9211e321ca368c8c80d701ac4d2817918922de437a8257074218220bcc5970e2e169c8b38f7b16f901ae4dc806b170609ec0bac66718cd01ae2d5806b17221e245c6406b938a1a1c2d587170d2a23dc12b83a111e63e449d183570f5209ec3ae86350e2e16ac1d082b902f205d434a88f311ea21ec47d87ad1f22507436782f1031e320c5108a2507820f0c29a835305b601ac1f7855d0a6501ae3d3806b0f3e216c1f983e5079d271638b89c493732dec13d89778cce313a1b0c36112ee26ce5ff8bf517d6165c20087ab11d6437c602497786c225dc5f689a9934a2f8a4bbc36128aa25dc4d485ab16ce0e7c83289b191e61ea43ae8bf692ef2f945b185a7073e0ff67f7906486c30d844bb8b8b189a31bc2cb839b0d9a0ff46394977936225dc2cb817b0b4a26847e087ab11d6437c9c58b9a92ef2e541cd879d0af201c488e8c3112ee2f324d8cc5717024e2c2cb909111da268e86f8c5a92ef1bf44bb43618e3e1e742bc817d223a18541b089a3073a26944dc89b093472de4623868913650d864d18323134a1bcc5e340718f3a1c7c81e836102fa18a42bc911d0e0615a42ce84e10e1225bc2f381e3036e045c038851a93470e7419189a3176127261cf88fd8cda23f24e3c61528cd271634384f893870874800912e93831c3c9e042b987420ae24bbc59912ed26f67b6840893671c544d989a5073a26e63af8c669367310c2cb84f8936331a44d28c46935f165c20087ab11d644ba4d5c75d190d028610f82c901420b424d4c5972939269e628839d0ebe313a4d2c597118d268e38b859702f6169c7df49a18b4a25f21a7d0a517960d3c5c9463f91c24154473874b09da165c31f499f8b564aea4cec52b0a523ada4cdd3ad1eee238a4cbc2ff136a153423c870b20c520962cb8fcb10490dbe1b79382904b05ec2cb88250c6a162a4c8c59709da16944c88f8a904b0ef4470905502f6165c2c585890c861b3c412412182620482182c3a1060926561cb904a93231eac9e8498fa8e6238482a857f930a4daa037c61907524f7c037857e931b10fc7fa942e9317186401583a927be241c0378446931323cc80f858f130b05cc809456181ce15824c0cf471d6a14ac7a5497f8b0e063c2c7488f8b2a223a4bec17b29151db627693fa825b04b43b6496f8dbe25ba236c7170eba199c47488e7240a423c44b846c92f7083c7fb46a382f6169c35148598f52216244fc20f280921663ae83bd0cde1562236c6170dba11ae294872a818b1bec44f87a91811027e0628fc510b211b42358675013e11fa3b5c6730ea6221c05f82870b422a6c04f86af12ae1dac23f49778d9a40424bac6f509da17da488c69105be4d2a451cead11463b421a7c3a112220d3a4afc595042522d61ce902d0efd1a8e38b906d280218bc47086a290a30d8c1cb42b985724f4a33cc5a10cf1213e72e895f1e911e86172892b0f4222d23c2c39f09590c169e082b99f261e12134cebb1da2228c0c78ead0a0e3d2207cc269060a07b2050c0a101f206e415c80dc854b0a941548ef48cab) (ReplayFast.packedGroup 6 0x26f40d2899c869f00540b88597134a0d3c5d791670f3a2ed21a7c01502e226942cb86fd21fe51d447388e1112e3dcc3ce8c490cee1c3c2ab93c70c2a2de430c83a90d220b7c7ab940520be50dc1a7417182e20e5c1f18b471796324c3ce8c8f279a4d8c5c943e387c62f345a493651dde23a440c9349190d0f8e189868707c62c745dd866f0e2e16ac90286fb17890f8e3ce836126c60fc21b0c6fd10b223ca189cc4316661c5c8e5936316f505c60b88c9318aa31b478888f7211e1e741b08c8e83cf0ea430c826103cd0bbe788843b11f61eb447b8699073e301c64582d98d0e0fd424982a3093505c60b883ef05b21e7416dcc91179a321c8a78c8c85b31e741f181fb87e223d447988fb105a225c3d487ad0eba0fcc5e286fd18ce09bc5c6839f0e2e320c5128a2106a23de460386250abe157416d82d903321ec418883131f860bbc0fd43f3a25e43fc5e443f19e2231ac9e48b8287df05c462b8bb118860b845bd83e387520b8e2aa940485c31bf4344839f12ee07820f3c2ff209a1c7c9b181e7202505c6171875705c2008c6378171172a0ea41e7c2df1eae4c94a02834f865e0f3a0b8cc310d1619b43ce8c91179a321c8a7817085c30b8c3ce82e1069d0f3e7f0881e86e740a42ab434f869e2eec60f8c6b17061bf42cc93ba869f3c44185c8f30f522fe43ae8c2885c7310c62b87170a422ec437e913b16f60b861d4826105be19dc7ab9405065e3f8414a41e783ce09f6381865483cf098c10f82831f620b1a0f0c7172155075660980af166505ee4f28a17134a287a0b8cc51191232344cf8c8a8287225c185413fa7664dca099c3af03cd04b68f2937282370ebc9c6405d8e0204b200ad1e70029010659b93731839005600a854900ba010400a8c0f02364da45ef8bf317fa13b42d386930f5623e4a50411b80ba0104607801516d62fcc38b85b917fa13b42d3884111e6407c349817117bd010600a8549002a0174020811a80f70ebc06d935b03a601ec0ea411b8b7205c42dc8323023604fc0998c93185e39b49e388f7211e135c3478143096210e4a068c848287322c1f686dd190904ce1cd8257271604cc63f86890e1e47f209fcba517122e4c5ba839d111d04ce41f87ab02f6500c3b68c40823731ec6508ba105f6323c4a6817b0959017600a854900b9021e0ec85ee80bb021c02e8015023601045b6411b810e017400a8323181a2ffc2cb912f11ce225c474908f10322fd438986f509da16e426b893b0d1e122c0ba8be11f6e17dc9b98173164e0f3c099932102360e6409f892b028610dc18183dd05c2301209fc13f03c207420a1c3ed0606301430b946682671c4c30a834f0a52519c181411b85a605cc2cb912f11da1eb44748869137626dc1df83c306aa0d4c1a881d903ba06345d381330f424e5c206857480bb005404380410646046c0ba805c82372e2c2b98c6e80bb046c02e85990cda1c4c37a85b909ae24ec347876311d2239c47088191046423c44b90551f661db45ca929d26e62f345a483cf06e60e6c3668143096e12c406383ed05c609f21b9c1e102650b8e3478429191a4c84342944e84fb24ac99089c71919050e21c8f950d0a323202ecb770736017208dcc3f19222e8c9c584ed05c5021e00a81430236010626b85b920b6112406d8ec50d3624ec1d7841b00823ddc043411b864605d408d827d16ca2f645f8835b8d12272213ec27d073e230c5b38b690b32459a13ec27d16ce2f6c5fd868911f90c8e3ce832309ae16e406d8ec512761e7423a896709aa24ca191c5b909ae24ec23a8579006e22042db8734828700542dc84d7127605d40a180db075e416c34d8ec51eee112420d8041010f0ffc7d680871996050427b81d703aa17743b741758b7205c633a88e30b3a3ddc8e74143864605c40ba8599028505d61ad817517050d6e12b83a10d1209ec3bd866d11c244bc61143238b72135c49d879d0e3e11d42bc87031102254a0b8c1710b2e16645b8827b0cce30a20b8c3230cda09ec1b986f522ce0e743508b8e826704fc099835b02e10f3e2ad85770af60d3c495940e86e71a8c5c8434f8dea1caa191c32316e6459c5b843238e2e1a2427c42e3a1264fea02ecb771862095c02e427d8b4e0ff208dc70f0e2e2fc205cc7170b2e169c27686e880fb1334455407b80f6046c1ff406b841e45aa02ec59709da05ec02e8370802b07c4035801500fa31fc6328c93181e16944be888b09da02e465085a512fa096e446908f193e51b464d422fa80a083c7fb8c9e81731e743ba8c9f17ae1c6413e8c9a80fb429403e80b917d22fcc21f868709da1a441d7822f1e2241a447b88f30b2a1a6480f8bdf27b2163ca108395032a0b8c6f58de70c66397212cc3f50bea13b47c58455131a2234063824d211e25ec168422f97e61e74788834f181502e603e817b214a02e46258687087e51f4a3588b4817342942b5407da14a2ff46368c55073a4f4c47b88f3211e3e441d7807d168e0e544528f3d1e7e17142e88f3b031e3b3a03ed405041e3fdc6454015802a26cc03e89a906061a042d3822e80fb2fb45f289b11e21005603e817b0b2e02e41d78323189a10fc00a825918fa44bc47488e1211e41547d9858d0d8e1b3c1b9863d04a62d044c994050c2a083c3088c7884b31dd463c8bc3072617d434193c5227e0bb44108b40802b)) (q (ReplayFast.packedGroup 6 0x3cfc9b1839f170507ee08d807103f50c4e0b880d71e2223cc3d4875d06260d845e2431384c23c4447987a90eba41349939013178a3c4447987a90eba16ac87f8279073e046c5c642799eaa06ac76b819b0332399475880bf255a01e20b8c0d702e2307c826827901860e5c9d48b3884f3035c0b88bbb183e51cc4738897140209e45c181e718d60b8638782bda82a155a13ccbbb183e166437e81ef227505c678888f30f5205c45fc8ba882e33c4447987a90eba51cc61440d781ae0e5c18940d79762310c06b82e116f6046e16f86912841035e38b8bb10dfa09843ab852108a244ec4738b7b112e18641d489930cee3d5c99282df0c2a035c197844d0aae0a5401783d918a60e4490640c7802a05c4063811b04f231fc53a944b16ae04fc5d283a905130a240508c408513319463f85950ce21a4464f82598b4a1d3c3418258827f319421f85a509da1d3c09f8c410b3a0a2444682ada8ae326a144c4ed18ca169409f8c41087e29d42c7817302630be41d2904d132e0af4a3b8385051204c4a64413f827e1a4a13cc2f9214a512c13c82ad142e2cfc2318b89225605cc233c46711e6407c99d859501423092233ce6d2671118e343843f0e9e0e7c3bf83e391ee515c63842ad887e0be42768f1111ee23cc47d908f203e1eb42c7897f02e644ac15683a705f244ac4c183a50a9a4134a3b827d17422e64a368b9c874f0e7c83e42ad9e2223ec3d688f70d322c5c1cf83c305b22d4213cd0a505f2312c4fa8b35040e44ac0b98225844a0284290422598960f8c9f2420789da4fd45bf88bf073e093c16b88f711e623ec40c901f0f5a0f0c4bf863504f206860cd818d27c9046e063874f002a05c417c870b0b2e046c011944b055a10fc2318b41143e19bc45088e911c223ac43490550fea119c5c5912b02e6163427583a70342028461341a1815e44a40d083dd024608941034467a8ae31ca231c59708021bbc3d5866f11d644bc3ce8b54855b008c2cb82f9166e313445084ed11c24154156912b02e60b8e0fb936b08724f7c60e42ad8b2e2cdc45088e120aa23a440c866f1702093c16b8041808209e4056859d0cea138424291b50872404c0b981f68237031c2cb801502e22694a2580b916622284474882300d62de408d8c490dea076c3408c4683b70be44d280b928962cc42cb88a111d2208c0358b79225605cc47587f50cde27944ef89e3061202846238c110bea17dc1ed80af1ede13bc278825104aa06840ed87a52625046e4f2811a80d7472c344839f0e1e312415683a500d5031e0b8801505c6324ca258c5518da28d48528f1111ee1a6484784630142315434390a5185e10ec6368c5519160fd47fb849b041e031c72544639e2223dc4118b470e2e1a1c5c9839f055a235c107834d0f3a323c1d28341026e322c37983f50e5214da171c01502e20b8ca258c5718de2d243ce8c9102f305e499643ef90321d2c9bd9373015a30c433a84e10b3a12144898c8685c700540b882e307de118c233871518d1119e171801502e20be41f784630d0e2ce43378a0113f627fc8e58b83225605cc2338c6b265a1bd447488e711d64ee443488970fea31a40508c1f0b3211aa050c69105f244ac9b083a90056099430c93df0aaa111c0f68317014111ae21d80af1ede11940ee81db076e12fc397872d0c3e1452233cb3923962e0c500811a88c73c4447987a90eba1e7422ac559265a320a20dca2702351036450912f22422caa1f7cc430e2e0fbc1fecc5318a21bd4340846d189d0fbe4f48b3323962dec08dc2f92256061c30c811b04f90b8e0b881e1a89600520bdcc4316f6313c34486670df607820b8c01502e21d3c171839702f60fbc632843f07e72d5c5eb8ff126c609345d2868b05ae02f464d43ef872e42941f98bc107de2eda1f9d0a5072e0fcc1f78b3f26c62e249e6879d18f50c3e1878f1087e70e5c59a89f5074a15348269363120e2dfc9e6827d18c10fbe2768f11087e0c3e479901f20c2163a0bdc2e3072e00540b8830f02f62c8c5dc8bc30cde1bba0bdc30f0b2e1bf487f88e711c223ac476882d112e41543fa87ad07de10fc200817b1432287401183a5209a412c483817304fa03ac63e43ef966e165c87f88e910324d8c5c08311a692316a187c597134a0c3c58d8baf114213b438b85a70e850c3e4d285970dfa51d45988597134a1bf4a3a936316f207bc8e542e3802a0c3c0b882e318fe1e7412dcca118ca10fc2d284ed04c2404c0b9825b0b1d0b8e0b88261214a0b8c5e0834f176d0b8e0b890a504c20fbc21f83f302f60e9480983fd02e631ec38783510df2087447a88f3105a407c2c7933b0d9e16541888c25033218941718b8887fb098480981730a9a10fc38181e7241a2e24275839f0b1e3ebc7b843f3887e098427689891e210fbe0b88c4b0f3a318438b8261202605cca0088d10aae316430b8c5c87c71a0462e434f89da3c4421f8988861f00540b8834f061e2ee45e186ef0cce2f42187c59704c21bf487f88e711c223ac476882d112e41543fa87ad07c610fc2008a1d14321e7463e8125930a03ae1a8858d0d8e1b3c2ab8f79061e0c442108231024a14540ee819f01d60f1a1f1c59721fe238482a88e7112e0984626879d18c61c4c7bc90130ab619dc62684ed004609843ab817303ee4dac2c48439183a168c331859d0bd2) (q (ReplayFast.packedGroup 6 0x10406b874f018e00540358c7f18ca2e9421f80a10b22165462080bd072e0fca05ec4e118fe169421f8261193e1c641fa901309da05cc4d6858f0ab63fca050cc65087e1d3ca17888d01420ab45ab40a198ca096ca17888b10f6223484786990b4a13b45398a6f0e4e327c38c83f5119e3fdc3e8910d0a72108410880c9029e1eda035c04101ae1d3c0638015214a4fd40358bc118962e2421f81d5017a0e7c13083a50141075621f8bc10e9e075405ecb3f049e0b5c05e8c7083ab0e7c13081790d8e4fe4479901f130a4cea0bcce6d27790496127843f0e9e049436386cb1efa4fe2092c43f0e9e3e2c9de888d0d8a3e12035c04101ae4294063801509da01ac2c88595024a2dfc5ae843f02f20e5c187417996ea1384130901300e226b45d0855b0df20d4435c4125a14a05e409241cb8f5623e44204179887e1c5c276884111e6407c2c78173132a13b421f8717108223cc80f858f02e60732092cbb70a420e7c1d28071024a31849e68b34824b0984050d04d264e09e4809406b81ae01049fa801500d60e5ca4e8b7f20c21e12035d3f500d5021e1038b3480d752741308b7f130a1e12020c0d7018e00542cb804100d604940bc82a70b2e0be48958c4d075243445a08173087e287c47488e711c223ac434889720aa1fd42c6858b0d821b1c2d1808718fa02845a081730b2e309c9a680af272e3dbc73284bd03b20edc9c985ee810f287c2cb85790396309c05793971ede12f4043417985f244ac0b983a921a218642cb817908021eac47590df0d220ea42ac866f04b2325a0bcc59702f21eac47589a282f313b41714125802a02e44d282f9225605cc1d490d10b2e2cc445088e120aa405c3ba8c490dea076c3bb8f530b3a4d347d58c1080d700540208ea1002a031c06b804100d6165c0928bc3189a287450c86fd087e05e463e912f11ce238447588ed105a225c82a87f50f5a406c0754179943e079a092c3a9024a10043d588eb111a1a642d2843f0b2e4f64317868322062f4a092c597177204946318713225e239c44b82bc824b27e40f3406b802a010406b80c71d42269400a859701722ebc87f88e711c2225c82a913d02e6405c03582e1117901ae00a89e503cd010606b8015024a01ac020843f03c205e45c58b410d16093c2298c72831b44bc5aa4179808210043d588eb0b2e05e44508b1882f3010420087ab11d616942cb817921be1562020c59728962cdc4508b81189a512c59b824f05ae19bc2cb88e911c2206482a804080d702e44d2806a82f310fc2cb874f0cde44140bc86c1111a3e2a035c59716f2512c59888a1208a01aa092c0d70e9e031c00a818d03aa2f0c6268b8b087e1a2c0928b4105ae093c05e8c72824b10fc37e8a19143a165c13081fb18fa44bc47388e111d623b4416889720aa1fd43d6812483f709842cb81fb054f437c63941fb887e238482a870303f626142c641fb80464d020eac597002a07545dc84010f5623ac86f8bd083ab26442cb8b8103aa2cdc88488e910320c420eac4ed0b2e098433b81d518c61c4c87f88e7112e155c30a898f183a13842ce864d0d763d24143848483ab165c4d1826100e2238482a84ed0afe30720c6c0d70b2e02e44d28baf16f21bf489d8715188d05f63278677223505ee1fa835682f3441435f8f8481af031c00a80d7146a05e40bd8265075202846498c55185e10ec3488c550d0e42946368c8b03aa52120bdc179192631b438b90a51726210447d87ad073e0e9482690d1168e0b5c466820f11ae3d541e18f0f069a2a4c1a08e65037a063475e41799926429462a81791796324c3439363072e05ec64783510df25054390417b946a079a0bccc9318da42945c9839f179631541d282ff20c605e40bd8c8f06a21be435c8f550ab606ac384417b946a23bc38f859d0af240f44d6835f09b905e66498717108223dc8478bcb185e0bbc647871f02fa322c30a81fa81af031c00a80d702f631bc0bc82a714720282153cb9528962d241b78c870df60fbc62b417998ae0be4618859906c209941d4912b21a205cc5a482a7015e10ec336859911d223ac43487f508ca3dbc25e81d90d2205e464885790bde32342d183738d0607521b0cc57186210ec33685990e962e54345944b16924dcc1278815103222ec47486bf22090a7e5c58c2726e62d020eac3f50d32423c24d907f1fed05ee00a80c701ae07540bd944b053e23cc3d4875d0eea115214fcf11053e1dd41f8429f940202820bdcc430e2e05ec59991cb16f627a4050417ba1a20e641d4817a83ab005406380d703aa512c14f875d054e166459490c5265a0bec35e91cb08362dc2153c75d224230a214fc015289623a447388e111d621a440c88971ee61fd478889ff13f6307c59c85990cda02bc9b98b83074a41343ba913d018609cc6348c6b02e6399437a846a83ab0be42908c131886448438b88e111d63dcc3fa93c716f60ea489590d102e64d3459981d51ede39941db8e5706ba0ff206bc0d7018e005463782a7053d0c4e3898372854f01c416d429f979a30c4a3988e7112e28e414f8b9526c60e5c0f38c910e260af214fcc3128e623b43d688e9211e315c21d866d0e960c4c6488c8d1fee4e14153829f180d0c4e38f817d191a185438c81fb87ea519a06bc0c701ae00520b8c11b072e262a06bc3a501ae05c418981fb072e) (ReplayFast.packedGroup 6 0x9e0138204831b00947f4818c83df1e4409c829b085200fa0f4c70f22861cba0f3c32f1161078620b938f099501fe115807e83bb098486341db9d763ab40c98f4883333a9c76481991e3d07564848f0f1dee0aa474041cb89c2072c327880483971aec33b8481268a0a5201cc2310071068608086e681eb116c07a419f84d60ba20c6c0b50a3a1b5404e417d8da61b642a94179914e12342488e8e82ef436432985630096011c73b4175a3aa01020b8c1651ed104fe1a8870f0c4904b6387835105da0e748f591a881d70e7c1d38f75278101ae41a806a81ab1d34344824f2055032606d83af1ead02be0d880ae8083479c02040c786960d1491d84c08173410435840af835a12da020c0870a920102043c0410b72005404380b9074a434474584d70262032409280eb0e92031c06a839f05ae04b40578c251872169c8b481a11cc502be12780af0ce210f49b98cb723c904b61cf8c2f19164dcc9e5903281d73a2c5ab8c93193e31045d2843d01d5049649d854d0eae0492075c6710bea093c342812c81ab2dd45c4895f172503262dc859d26a1031e5a38b3f12be2cb205cc087008216e400a87570a9a035407584d71276049400a80410b72153406381ef074a43443a5848b019204fc2cb80b9081a2e1c589896d12e22dbc5c288e911c223ac37a866f015e10f42fa868110d21fd445d8465076209341288255202605cc2fb819f09de13c40ee93ee827f2e445c18b8f0dea1a042368b8c82631a3c9258d8b128503ae00a80410a9a16e43ab84d7127603ac092c2650056036c148821f1d8a1592075c0150082021c06a83a521a21d2c184848b06d203ac5c58ba316322e5427686f5265a19bc2cb817511d2239c4708b7710d2206482a80af087a4dac1d8846502e605dc5cf9013222e09347c6945903d20bd426440eb8d1e135c06a83a521a215343a585b901d6165c092866f049e22844748819211e4dcc063829f187e30ec0b885f50d0a227421c84b107da519c30b8c36824b165c5a0818d09da23a4470817520aa2cbc336936b02e6404c12680d716a503ae5a48c910dea05d49bd80af1861035e2fa868507b503561d282f90eae1c7c477916b136a1e7438f870b0b721cfc88e823f086a134c06a40c9a78e472c47992310ab1021e00a8041010e04fc06480eb178231ec37c870f074a31b45088a1505fe418c0b9854d0b7204940638b89184a4f1c21e859511ea23cc47d882d112e407c3f980d681d71c5c17f83a520c605cc2a685b909ae1a3c09280c70e9203aca0093e511a2165417d8bab18720d443c98c3481d7323c5e58b9306a20e7c46b93c7168e23d447d88970f5a155c603861505a64c82064c13f010e010400a8c7f192613b417f83a520c605cc6508bd706a205d464f8c4126d6222c44b8793193502860178406810f04fc06480410b72005404381310b2e135c347893b0172028422888e911c2423c82a8125074a153417f817d20c6332c45b8173030a18541248179087219842c68ff10d8e0e5c14188cb041e231489d8b84810f04fc06480410b72005401180870b2e135c34780eb17aa2f0c89788e120aa0e9417f817d20c6332c45b8173049207dc21c817881d7010434784d7002a032409f80870b2e008c2dc86fd21fe239c47088eb11da20b444b90550fea1eb41d282ff02fa418c66588b702e609240bc843903ee31f450e8a1901d505e625b8fd1208505c638c87131939021e0be8ccb18de1854043413f86460102064c0410b7200543ce8125019204c42cb83a50a9a0bfc0f780c720c605cc05c80a108a244ec47388e111d623b44b68b5912e22e1c5b7882d112e41543fa87ad087a03aa098c1250b7209cc2a680c702622f245ad835b175104c613986fd02620c2c9e38b91229e2e32098cc2b171e166489d412587524d4c7c440c9802a01042dc879d0046031c16d8597074a0bfc83181730192028463e8bc3143a309c50c8451087a239c47088eb11da20b444b90550fea035e3d680ea819313b40648bd5101e2eb2064c4ed0dfa17dc61f8c3b229e30da063c68f1b16266c818924a817b11241ff40a18dea1bf45df4087990e32445e683130eb901ae84c840a808307c400a80c701ae010403583a9010e29d405090d105122d5a050cc6518fe0ea40b885a509da09946208693111a423c1178b57072e0e04057934e810f0054035804101ae021c17c912b02e6028450b846718950286035801501ae010404382f9225605cc85284ed120a0be4895817313ea0892043c01500d60ea430c80c70eae3a8408d83ce80d7010406b80c7002a01ac0438c7f174a512c09f8b56810f1d3c85280a10b2216540438c4b171230941cf843f09c202f459f812501921b1c1f18840824b285c09840c982e626b42c785790f5631ec47c9126817b434434e936d03524fca043c5910b2a429405e808701922dd4092834e819342942c88595017a021c21f871709da210447988fb203e1eb42c7897f02e605e4064412589c2195c135812482f3138482690130cae04968da8a93284103261d38b2c817b1c5c276859121a21a749b680bd03524fcc29040a1a7ea42940508c4b17120e7c0648b3f024a19ac63840c9873e10fc9b6817302f2162c36381ca81434fd485280a0817b10fc868936d073205cc44440a1a93a4fd404390d126da0e640b9841480d7))))) (q (q (q (ReplayFast.packedGroup 6 0x19243f440058b3e0014003800d016a069400d86590cb606b405540078ca200142ee86df0b8e1e0c00680b50036026430091d5010e001a006c0050b8e1bac36f85530ca217743c186590c9217e4043800709624b3c35840078ca21b7c3c1812e800b0084006808d000e011c2e280b50186041c00d80010cb2196c42e80ab01e61aac10192111ae2377465a818d000903ce02d86510dda19242fd80f324ea47da079c85d249e0cc407940c38042030c083c64500020f746ee8cb512c6337498e8de281870a64927801b0cb2196c05581c504a9001e02385c5016a003404680c31bbe17e437586df0aa620c4300840b000d030e11780c2800f001c00083dd1bba258c66e8ddb08de3482046c00d004217ec05a85bf008e1714083801b00b6167404c830902ee0a149b388d504de0cc40464177a4fa006c04c832d03a5041e02385c5016a16fc006810702ee45e407f85fb050a1aac37586df0aa600041ee865b0dda17e49f484370816237c300834b09560cba0bbc00d016a16fc02385c5020e196c3248293249e49f2083d24b039d02360c68d5900060a22023cde7001b008412d85c503e602d40bb801b0e1a016c0468279063a041c4188813044a1aac1148523008e00342b1887d11061f1c431822d00020f743e782372446132a116ce1b1c664a8467542298d5620c4300815d00020f7436f86eb0bf21b5c2058379086e24c2023c279004208a4116801f0002011c6728cdb222a3352116c021000200ec3d385150f8e0922114c0010076389467580470a29089618e865b0c920a5436f86eb0dae0de48ef410780361b7c32c865b0dda02ac1129211020d089632d864900361964055815d0dda0714119417784b6171405a81f3044a4ab48bc85fb0bf2089408a8031011a194432486b50bf21bac36f855310621804205899923f64ab411780070042000401d865b0c9212a414a822d23be145412c81771ac9089600f8225048e45e2112c0210ca2192405f86b50dd61b7c2a9822f000e000401d85f909524b3c11691fb13321e9c28a87df1aca34a447f8d4883e7096c05a85bf03e6167444341f3803e089413c81f30b8a08b4135801b0132180401f80210ca2192435a86eb0dbe000401d90b3253e1e5466b854f04521e5c9228d6884d717142ce832f039d096e00f85ef016a096c123826b037a45e2135c01f04d602d412d82470bde45e432c865b0036071c0554247848e456a05fc319017d09ae2ce86510c92221c35b4225863248f44c3401f8af209ac6ec805500a2007c11286e5123626642e3896e84d7007c13586e504e225ba135c5e104d509c600f85db04d715e405d801f0dae1b7c13886e512de09ac2ee801e84d7007c2e3801f0dbe1b5c39e826b0ca23f5432c801f0b7a39bc2588225025d09c62ee874084ab36fc6ac425180020f745af890a8417000420784171c0d07ce2fd828d063a082a00fc579003d04be3cb8e34809b0134908854a81e7000401d8ddf1a7e063465a8d771b4e364420c8271009604ba05fc65b0c92489c6d0403f8006358c0798d54803f007c36f86d7007e1d042ec80ba807f02fc00f81670dca07cc25e82250dbe192436b873d1ce21854356824b116e13a4270853f010600fc4978dd91236246448a87191b560fd421d829683e717644b7401f8dbe1b5c00f8a50818700041ee8d5912c632d40c08d3e803f192400f80bf249e030c14c800107ba1964241822512c6377465a8d77031a2b4453e81f30009030e05d82550e6e007c05f8705018506361288d588187493c00083dd0ca21bac32d8649130e03fc0c6859d0526030a12ac0bf0be209cc12a42899aee10b46c842738ca2192407f86b6803f1e7400f422d84e615f41168d74845f159c117427984f20b346b2404d809a011c67040218002105c20c8e14803f1b7c36b87410be2096c05f859f003e008212dc6510c921ada010c6df0dae1cf412583191fd200840b3864904b60e5c35691c70ca24492112c5790dca25bc14482250dbe194432486d70bb23f5439e86ad0b3e22dc981808685131b944b7822505121774135859f052109ae36b86df0e821cf43758dd904d6153a148c2890bba08943288fd5010d0a2611282878f3a17ba13cc15b02b2355a139c57d1b4909ae73785bc84b714141cb42598ca253448bc900484a305646ef417799ae000401d800302ee14543e582499c4638549508ce484531bac36f8228845f35940a78d168453153c0434225844a1704117422584921b7c36b8741017e059c112911d1de5089636b82490dbe1d0405f81670e7a092c12882310452194432d86ed0c920e0c11283190b863fb41cb8fe90a0a008473a892a84a315e405f82490452094405d859f04b109462df82510b3a494212cc6d704921b7c3a080bf0462194432d86ed070602ec18c85c3072e007c9a540bf80020f743758746803f194432480bf01fe0a1c00f8e7510a1092637285c50491095688e898684a31b7c32886d70e7a17c4356942112b908961128cab1ace065469a42498b9625ba118c5b5002908be372857912dd08a636f86eb0dda1b9436b85c70b9a1dca113c60d141501ce03a80730c59089644a8d4b033632a20a6c2251aae053468b42258296055c68f419f872a21b4a3b819e842344dc2444207898a146a102c229044d07ee20883f9217213220fbc69f04fd) (ReplayFast.packedGroup 6 0xe0200cc0050a1e14040ba859102e6032c00f91d502ee02d400c417795e62c4456c8afd12ea2c3a025c7a9203e012c03a86f51f99032e0ba85910b4616e42da80ab009a032c57d8af109f62b92097caf316222b6457e8fb9161d02ee37a846c81570004002850f0a024832002c00500e71e5403940a9a70e50ba002d1d5010616440028b110033015c3408b08800b00142f7879d0106164400c812f011b00fc023879701521bd403a8fcd11c23dcc9e380bb0b4e0232023c04700ea19b43a280ab029b0e7455f40aba1d64fc4055412f8b222c3c56c8afd009a2b24897866d0f2e23a44708fb300f62a8c1cd825727460f6c083c685161500662f7879d003202d60838797016a03ca083c03f020e02a437a80751f9a23847b993c7041a416c01580bc815302a457c4107807e011c37a80751f063f344708f73210a1de431d8689041a4e7c0b9858b15ed011e56a8af915de403437f8b0680332c3c56c8afd009a2bcc37a8fcd09da1e5c38988e9008e423c0b9939f041a07349d3901320960e9400c8661033e0fb458594a528cd00162da85910106168c0028b1115ae2bec57884ed087a161c3d588f90dfe2c2205ac6f5012a087447987a91f9a01d605a8ace800b164404185c5000a168c2dc80cb00e903ce56a8af9204a2b8a065d4130ec2238482a8f730096087404acadd15b63ee456540758b462c3c56c8afd1f722bca025cad515f23e6c57740058e0615a400284f30e3a15bc72880750271001600285a300962c4464a8ad715f62c0c5848af1158e13b421e86690d02161c44687ab28164f8c55089111515012e00280338b46504c025876111c23dcc7d9908528f60c0a002c0010ad21c0c00284f30e3a15bc9058e50800b1c9c01985a31d1603cc5888e6d192a2b5c57d8b0316122bc421e86690d0213b42c3888d11161eac34c908f113a21ec47c867b0b722b941fa849b119e05ec00284970a72039c04a80cb0c36108490c40f38b72504c2d1804b0ec223847b9908515da2bdc27d8ae081a325ac16440c38e220d4c30f872c817f01d42b740bb80f62a6205acad922ce2b32055cabd22ce2b22054c5a715dd023603d8a968107475404340758002059c835873280e716ec2f7404796222b6457e80470bed015e57d8ad704262bc2026cb1100972b645798afd1f6e011e37d8b04807f1c3ca284023a6da2182010c001066d007e000920c803707bc728400d81c2147a003c52b11b500162d287d0800719bc3de400180021944324800d0bc61784358801f0002178c2f0843501510006002801f00020f7400d805300aa01cc010800d0bbe015c003844f07ce35b41228003249e0942003c01b004200342e480470046177c000803f08be3324010801b001a177c00f80730c92194402a80070d65011e32880550cb2013c25d86eb0dbe526c00f807300a234bc6758e0f1af238ca011c6eb0dbe526c00f807300aa014c02880051c5a366c7058fd3044d008600d800500020f74243800d0042008c01f9251128100fe00f89d5139e185c4e54023809e015425a800500020f74243801f00e6386c675845904da26fa010c01b009e015425a8051000a1b7c37580471c563f4c0bc949b13c9006e0108651001a006c2ef85c90862192427484d70d66020c2b6857b0c3a206c32886df0f06008c00083dd1c6a36245af8bdd1901008600d801f001a177c39c84408007000c0008e110686374a00dc00d0bf201d401f8021000a00041ee8487001a007c32886590c92006c6b58d631ac2116435885cb096235a42468c17182a185c60c401b807e0084002800107ba121c00686510c92000c02585ed0ada15ec2bb87950d6a187449991230036250422c88871bb9006e32c8651096200041ee90e5000a121c00d8e1b011a35fa00dc001003621d442a83df009a0f2c707408d8bfa3fe4619404d804600041ee804d1c1a36345ee8c28809b007c00083cb03c20f846c288bd091a185c0fd404b807e00342e586510c921ac201fc021000a00041ee8487001a007c01d86510cb2192439c84350d6e00fc3ca92b10c5a172c0118223047e01346b18d691aa6105c22c801b009621d44268653029a10142588d610796123496485a71825013600685f900ea007c00684350c5a08fc1118739256200fc01080010076082c2a5880708b2006c43a88550ca60f7c0ab83cb1b890086002800d0bf2359c0018021008e013403ac56d1f5901360028e2b1c5a000470b84170ca2192470583cb091a1ad426481fb10e218343e38d9b2246484414e80d119cd011e00285cb1c5d0086002801f0e7210d46d992b10776372a00dc4590995003600280ba800f014c2fd828504a100162cf801f000a01cc02a805300a21b7c3758007293600342e985d91332068a006c651000a013c32c8055000e12ec37586df2936007c0398051001a17544cc8a0f140e282c4f2861710bd00363288005009e196402a800709761bac36f949b0f0633b470080871231001e2e1801f000a171403a80a8800b00142ec8de7000a003435685d90ba6007c003824723e2176c13c94bd0ca21b7c2e18783000200ec3248ccb01064c0c02688bd1ad238cc6c280030f15003600280070bb2379c2ed85d9001a167c05f8a9e801b379c92d8025255e2a7a003c0050ba602d2002c0050baa007c3288649000e1ce435840078ca2)) (q (ReplayFast.packedGroup 6 0x17842ed8f211e3a3c7c0a7852b000e3c5c20c80d91d7243a400990fd089e117c01ad1871ca9001e2e78f210bc23c7429585db1e3e001c75392911d72074472a819d00e9001e0e780d30b9e3c842f08f1d0a56053c2ed8f1f1d02001c75c858502ea1fba003c1cf020a0594211822307a201542ed85e11e3a173c7908dbd022a50e40e88e55006a038400384211e461efc23892c1085e128c0bb803105fa07b48fb837b031107462399186839f173c79085e11e3a14ac0a78f190826073c0d38e8121d2158c24a801304ee21f20e7c5cf1e42178478e8f19082614ac0e1c12b1d71057e76481c3039e17240e88f1d1e2e16d40af41d183863b240cd85c91e3a10640e88e8101c6002494a8eb883a3070c2e48f1d03823ae409585230a5a4cdc78c41c39d9217ac2f680090385073e764813d1d92066c78d80f12529070e75c810f1d92066c78f85c91e4216140e18e5508ae024443b41c38b9204dc6de81c3099a07440e7909b05820b1403941c39d92066c75c92951d92038c1978e80837f22a40ca809108ba45f4059415f80123ae40558f19082614b4095413d80123ae2055c4a10c950026108815f027a066c78f80ab037a070c2e481c11d663c6c740814b04321fec86687d50676002472a8ea70a16210c956831521e20df440e9434815704f41088dbd037e3a9c28692ad09fe02ac4b441bf83b2066c09e85ed1e42085c0df82511d65085e0a88123042210c409e815f03361c2c12a82511d66085c00485310faa3c643fd88f11d0212941eb42558e1636f429182171d6614f42a382f7006508460ec85eb04223acc78e815902be04f40cd81c303823a0407181df0ff61f540048ea7255a25a2128c32d066206e41288f0e82bf0c2409e819b02be3c3c0df8eb3066206e4128cef71d020b1c124c2a9034108460ec81bd0bd506fe09e8eff037d057e09e83091dfe3a9c0cd832d1d66200c184813d065a3acc77f815e837f3a9c0cd926e82bf49c4753413d82be3c1c0ab819b037e06ec0e18e811d66038c47887f9235e1f7c79082cf027a122c2918796833707640cc8f1f031e3ae478592ad033639540af83771085057e0ec8078828f038c042c1c71d01009e0b58f0702be3acc0b68f1d02ca3a9c04280fd028e3c6c2e78f210a560844456830d0fc23b8c3ea8026828f02140af816d02ca05ac0a380fd0491092e78c87f10dc1092678e8ea7083a22cc7838eb304923b8c417802789120c247858fc7051a009a124c10b06920c3498942478292042c158812904461f643ee84af0846215c4338f231e2e0f9431190e6848b045404dc09b25f643440c441fb89d2449205fc5710f3a181c38e80710f3a15a481e80bf008a1c6a05fc4f30e061c7405f409d8cea110c3478979013a07ec5494005800a17c211fc39f07362b22119c01b0bd508be18f83550781084610888ac845b014474442299f663dcc2d4947a844f0dac2c74225803617a20f4c175159906860d091ef1522478c0f88aa30e2e4fc41ce86d11532068454886c923de07c455185a7073a486c3be41a1a3aa2a5a00cc7650baa006209cc6f906a207a2079c03f15e61c4c58740bd883a104420b8f1d1e323c5c392807a812b16e49a8408381ce123c1654075829e042c8ca40578dea484a026c5c10035011e33b8046809710843d9401f8b7202f200dc59f000a176471480198032006c0418afa8037475400d800509c2135c00c8591010e2ba457e8add0f2e1c5c343804b20e5006e00285d9003d006600285c30bb212f42c8808300322c4427484d709c22b9421f85a90d0e0134291801b161a087476d8f6711ee1a6424c849701c6104c3d9404d96222b9434380568033020c00285d90b2213a427384d709c247540268075003203ca026c7970099006e09c8e510496006a03ac79700ea409404a4001800206820fbc00103ed05c60008170842700047b4420d800209f2008c0010021027e000809e8417000439942038002255a0fdc001051507ce000894a83df00044ad41e1800209fa08ec0010239074e00087c0839b000416141a3800246320cfc00125790636000920082f700042b24179800240c20bbc001262104be000932481470004051411780024c2a04ec0010139041e000849e8197000415a40b58002045a055c001064d0236000910e80f70004284407380021b8a023c0011fa100ce00086f0803f13a4273801989c60dd2002c59d00e6475400c800502ea164400f8033011a2b5c57d8af1161a2b1c2d384ed073a3e5c7d7912680673a2c5888ad915fa2c3c564812f0cda10f437a87971f9a238403d8aa30736095c36681071175007e2c885a3003e00cc56b8afb15e22b1c276947d1f2d00ce2d18047003f168c0974019a3aa00140ba85910032007c56b8afb15e22b1c2d384ed1f2e22443d5909111f20a1c57d85a70e2e171488e8ab505da0e74a46836c803f0a1c0ba80050b2200ca00cc28716222b643368afd15e616442d191d31f35001600080050a1e14040ba8591003202ac00f8fa102ee032c02b86890169032e0bb803f0196012c479877d073e02d2065c001019505de000812f01971e5c347901308f21c94432401f8002143c28085910b4617147d0812f007e007c56b8afb15e213b47cb87ab11f24f1c05ad13d0419007e097803f009623cc3be877907321a2410682651222) (q (ReplayFast.packedGroup 6 0x13c305415d809e254a0adc04f06c5055e027892a828f013c0e94037809e00da093c04f024d04f602785b6814f013c053413b809e05ea09bc04f0a7d04a6027852e8247013c27e4119809e139207dc04f09c5035e02784de81a7013c26840cf809e111a045c04f098900c6027803080ab013c045405383ba46d2027c175009d014612780d6809f013c8f3893e809f015402780d30d3624640298051125e03ec48783a523aa0bfc1a5891b0e3e033c49b40fb83e2251c1ce875f1251034e0f889470b6a16e448d8919124224bc067893700e2409448a40cf83e2251c3798617125102f63438364816719bc13d81a0814346b428c80450a9d02662e3804c811320f447b915e810b05d455940838aa205f4794908a80f70b5c0034079a1120ef2033c4911d0901860c7897280671b4c28b401d82ea0682004c4290142428a003c0071d6600cc0048f1d02b2056c7648f07065a3c3c19881ad1dee3a0416381750491002601980091d92055c78380071d6605447538dbd033d00260048eb90066018400e8f1f000e3acc2f085cd1e363c842c281ad035e3a0478785af092245643e487ed02ea01661ce81188013001c759801d034a00247644033803a0164764813d00b23b2400e819b00ce01d40198e8080eb038c4b088f080cf01d4019c0071d6600740198f1d00ce17247908f1f0b0a4a2c0b1865f01f607140288dbd00f20ca41988335060e090c449807b110a320203cc05900f101d624580331e3a019c2e48f21000e3acc74084951e32151441a4067803a0164764819b00663c7478f80071d663c6c2f680f10432150c3ff886300ce122c0e387f10c963c5c22c84170995019e00e80591d92066c78d82190ff21f1c07885ed000e3acc8ac808480b300cc78e85cd1e42178478d80071d66007478f81a51d72161402c8ea7032604340d68e811166024c2488dfb0199016600e8f1f00663c742e68f21000e3acc0d28eb90b0a178478d81631b7a06b402c8e81116605d40498491019a00442a087cb066a0cfc05e8205123a194a019c01d1e3e001c75980331d4e057403381a51d7201d47908585235e06bc0ba8f0f0a822bf41ce839f157e44ac0d04075800e3acc0d880679d9200740cd80071d66156c2f581bd0392071c75c8f0f1d0206cc1548ef7066201e201ac4330f3100ce2ad801d000e3acc09180331d9217ac0cc81470306043440b4033806a3c8400e8f1f000e3acc0d28eb903264ca408685850fa61fac0d68032806b001c0d88eb28067202c740401d80663c742eb85c10ba63c6c0038eb30a0e3a9c00e8e81037221ac76480f1019e3ae200ecec91e42007475c8175000e3acc0dd825100f100760a8818b003900ce0038eb300a236f42ad801b0bb6171c78d8f21083a069475c80350a26016c0d682f70a22140c02c8e8111663c5c01981a30922456401d833f1e0e1f2c1029322806b001c75981a51d723c6c7908ea702aa04340d68e811166009e24891590f961f5c009c1750251001e09b800702be004c78d85c30ba6009c00d804f045a00d2013c00702be004c78d85d31e3a170c790852b003608b448d401380263c7420e80271d02001c0af801b00aa3c6429691c121d1004e00980070a0e057a013c04f0026001c0af85070035004e0038ec901e2052c7538013032e1ff40ef40139d4e004c78e800702be009c2ce832e804f001c0af85c11e423b24078814b1d021244013895903bd009e003815f0b82009c2918137006b3c2c4928014804f001c76480f1029622b43ef87f902ea077a009cea7000e3b2407884bd02be156c20e85ef00263ae40e0801b1d02015412540139d4e042c078818b0305001e0038f1b00263ae408780270b8e175c7908f1d0a5637b2013c00700263c7c0338f1d0bce009c75380351e3610740e140359e36107475c80351caa22a40ca809108ba02cc034c7c510a6132a01ac52d1e323ae407e81b51d0222cc034844f08b200d2034c52d1e32148c20e814f02ca01242b0848b0c963c5c03484af1e4600e47718075046e08ac7838ef706363f8203ac03b083a4cd477540698112088c20183c91001019e0138ea71e3e004c75c810f000e3c6c2e68f210b0a06fc72a80fd00ce3c64213807500d2148c04c8083065d026678f8eb90b0a3a0445981750411020e2138fd70132142c41d407581fa3c6c24584911d0202641978f291d824bca034c10f0b5a226444d87e310c61f3409d806900c245642618e81089e0cba033c10f0822123429885ad1132226c3f18863010604ec740806125b60cba013c0131d723c7c0c98149021e001c78d81290fa61f643e387c300ce3c742f3841d10fe148c2968f1900ea3c5c22c862b1caa03f40da88b3004e091a03ad2870c963a0445992e680cf05240098eb9021e064c09487dd10f2001c78d85cd1e424a442cd8531089e116478c8035808a3c5a009c0071e36004c78b81a71d0222cc03a803500ce3a9c0d58f210bce0cac78c856d0c95019e03a80131e2e001c033403580ea001c0098f17006a3a9c033c50b135900d603a8f1f000e3c6c0d38e8100263c5c0a4810b006a39548c381ab1ebe019c2f3407580263c5c0038f1b0b8e175c2888f211e3a3a9c295841d12c900d60ce912d25dd004e00981ab1e41004e0038f1b0026105c0d38e811166124495f4013889e116c01a40078b9e) (ReplayFast.packedGroup 6 0x3d0c01d83cb00fe1e8c77d81e5044100560058eb5029e1f34010800f1e8a04140b2804923b23bec01a8f4d084208d494280171e821eec72e400f804e00840058eb500523aec00a80df020603dc07e80071d0a39740078f47029e1074011848b091e3d0c3258f41004a1f843f290cd0f9a005c8dd82d5250500960148ebb001e3d1c0058eb5029e4572011c00b098e3ad200ac015001f00842eb85cd1e923d2c0148ebb0b0a002c75a810f0a163d0420b845902ea003a00ac0151e8e10740058eb500523aec0278044802b3d1c20e80291d763d2400a8e5d032a117407680692595005625e80210bce059400580150e161c0c0db819a802b12f401380210bce3d1c20e80291d7605946f58015026a084c0168025006603041f4800b1d6a16e4095840325f9005625e80270042179c7a4800b1d6a3d1c0a780291d7601241848023002a16e40da81f51d0a14b40738f432132192c98b8f411e9a116401c8ee906363c9c9e78237023d008e01182f900a60e0a014c021035600a47a48f4b022a0084a1c84bd0352069c4d68e850a163d0420b883701363972014c00b1d6a00842838f47029e14447a085c7034e16747a589811d0a461c02c8e5c804f00840058eb50a46009c7a0856d1e8e053c01494390e16422c0268e5d0bb63d1407685c7034e03d40338f4a80b3038424880f4809b50e40d482448053009c7a0856d1e8e10640058eb51d7600a4022c0d91e9500a60138f410ada3d1c20c8028804f142c00580270aa201342888083099a0112026c5110bcd009e7a380270053148c010800b1d6a04ac0d58eba804f008420e8106804300840058eb51da2052c02c804d1e92009c72e884f0052142c2e48f411e8a105c953916480533d2476880590b46002c75a814b1e8e17c425e802903823aec03081810a4614b422f8f4301563d02014c00b1d6a3b440a58de9041a3a141d5808f03be1fe43fd87c7219a033497680b108761a2c230824f0f7221bc24b84130a5a1eca013c0271e8a3d242f8850b1e8211642b685771da20164010802907920f2c9718f428053105c1ef880d10e6132a013cf49004e3aec270895c804f3b4402c800b1d6a063c94a4021832615b4768819300163ad40a585070bda0084013802d022a4b749618ebb04d23a142458074804f064c01085070bda142c7a0850d02d2002c09a802725ba4b0c742848b00fa13640f38f491cba213c97040278bda3d240058eb51da2052c01480271cba213c22b845f0ff606048668ebb25da0624742936100ed009e01485ed0202030403e806a8043064c2838f490a163d0476880591e96002c75a8f430a62018475d80211e92002c75a8ed102963974427845708be2402010c5ed27e62572005c0c3004e002c19e83350431002e0138ed100b2058c0ba8deb0196077c02d87fb0faa1fe43e381750042009c7688183104e002c75d80cd03723a12065c163004e3b446f5815100b70044756405981d203c472e4021828a122c02d8f4b004206e47428491092a3d147a18425081100860138ed100423ab42458ebb1146043406580590305032e0108ead1d76043401388a31da2234c7a240218186143427f80271bd6068c01082188187009c02d819280b337ac07780e901c63c2c72e8e85065e426c23484770195009e0a281a500b2016c7a581ad01863d1c75d8e850126044c2ed802682273aec756810d1e92076c994858525e1009e75d8ead021a3d1c0aa8e851e8a039c01340c3835e3cfc0d68e85034a016c7a58deb022646bc825814d1e9214ec28181ef067e3bec15485db002a030c0d0414da0963cfc75d8585002a053457e405980b63d2c2f085d71e8a3d240d28ebb0b0a06b40d781751d0a3cfc04980e7092216bc06687c90fda0162083c5cf1e89016e0d88159037a3aec0d98ead021a3b44083805b030506ce0b18deb03923cfc192833500210566768805b1e8e05640e481bd038e3cfc75d8e8503660aa477d8331064908661928f3e820f038c0e38e8480b7041c02d81bd039244041184107837a228a078cdeb01e203bc0718f451e163a14197924b0cfa11a414081070196426a10bc473065d028627980a08423467c25c852d07f508362fa85f302ea2bfa04bc5d3012d082600d85f0840f2b947fb8b08840b47543cb41ff81e2107c3fb8eea83eb07d40f88af283eb479c0ff8af10ee22af40388aef040a07d43c48aea840b2af457881a104f6199c57541ff95e207a457586fb0cda2af41ce81fe80bb167c02e41ff8d422bb20fad3690f2d07761ce825322ed074e2d0868f099e110c33c876b071d030e3cb869701b6007c25b40978bb6006a03cc75d11c23ecc9c488e7112e23a43da86fb0736199c03c82570d0a185c06184531022181404b83cd05e502e6267868f0cea02e44bc41d1955a2a0c9e68af8839f110c1fb41c5a3aa00fa0e1c43d01a906fe28d83390a3106ee8ea80150341067e10d81fe833b2ab41a88af883371b4c36d80c6814b1bdc387839d05da0d4409686a5105602948f5819b02b2211446881f5077e155c077862105b9066e176839d0c8217fa0ccc6c30d7a476a0cbc0a7034102662e285d90bba17540c5404f809e0262026c04f0099064e0278232800b013c002418b809e089200cc04f0031007e027801e8037013c00d417d809e081a0bdc04f041905de02793e882bf)))) (q (q (ReplayFast.packedGroup 6 0x1562015c05d073243443ab80691e0209941c4831710da069c036805b0056061c1318333006213d40f7406d80ba0e640348f0107124344132886d034e427a034c04d00cb0e7c0d0404d80ba0bdc1cc816b03b20d341ae8359026e01340d0839b159243449d28a8d05ae01944838ff10cc20dfc32b935f0342069c0d584b7040a0a9473f4065961e0e2458886f5218a41441e3404d82d601741ac813706ba0e641a68065009a019c585806915cd01ae1ca800a80d32c3c8f391d5162207d4a5282b880cf16e406d905b0966075c19883b2809b01940b5805d06b204dc1ae870b0732069c0d58b0b009a1a5c82d84b31d8a19741d98333023901362fa8ac9161e2b9c3418f57151a094c8f38b110dea19bc86288e911ca4dc40268ad880cb01741ae8b0f03b20d341909375227a2c4454681a70dea431447687ad078e0b4ca51406382d6069c032405d80ba018c1cc913d05fe05ac82681a7034a019438f834b043e05ea032c36721023bc2031c1a1073e068402e839900c601941c593a500f62a32032c06303c6068417f816b20c6069c0328367210208f40ea406581f616040144063a3aa2bcc57e84ed03c60bfc021816b0132178c3cd8b1120c61bf40b98eff034a17dc28c91ad15b2031c1f480fa80bb017411f81a080bb0e640b5806302d6018402e8367210208f43238fec80c72a3c2f2879d0d220d9c840823d01a101861c9800a80bf05d40214029805205ac02f813d0e45017e0f1802880b7035c9d2933305a100a63ce8029041100163ce8591016e016c02f800480b7016c3c085790b221e7427484e70d5a05dc4aa819080bf1e0402d85790e061e74081816b0e3e057202dc7810af21c0c2c8879d0ad201c402f805b0e6206fc253817080b71e042bc85910f3a15a4038805b0d75017e3c085790b221e742b480710be2016e27484e702b61c0c0df8167016a057c1f58032805313a427380fa800b15e400240138b3a00a4546805b0d1a1d545f7803b01fe004a02dc5590b3a00a4546878d15160f7427080450c2a2042014c5590b3a013402d80710051016e2d185a926a229fa014ca89005229ec3c48055a3ce2a2a014c59d00b629fc40483e9276e1a3c3ab8055002600a4040862d122d016e3438a8923ce2a2c48692ba80ab02749db40538cd62542026ca830b3a19d402a9351276e168c0568af500a62bf40268af9016e2bec37d90c526f623840d08f731f66073ca3d8abe809b1c9c54180550b3a2bd433593510b4619d402d804d157e07440e781a0809b2bd433a805b157e1ebc02692bb15f5016e37b8789073a2bec0448f370f6a074a02ac05500b3479c57d4055950619bc56e805315fa1a1c0388af9040a4aea029c6750f2a1e3c00591f5072901363408af680931c5c27690b511c21d84317863520d1010e8f38043154a01245548aad03e22adc55a822911c2014a021c043010a01c40264043809a01540d0804915522ab40f88ab70e1e4ce447b88f3211e1ea402c8ab50d224cb453c82df286e1854021873b1561016602c818d1555016655681f1156e1c3c0248aa9267223cc80f8055034216a421f901b115d01360f88ab7155a01245548aa7204a013202ac04915522ab40f88ab7073e479c55a944711e61ea4029c75d155d0126024804da3ce2ad2024c04923aa2aaa024c0490b222ab40f88ab728ea1bec557404980aa1d4c55a8049009a2a9a024c80900aa1d4c024805303420b7c02c405380aa1d5c5528753156a07c40298ab680b30f742678ab50d1e4c8430a8811155d0156024868f03e22adc8f38ab5009a2a9c2218179011a2a940d0805384f6199c557404d83e22adc5568593009a021405f8aaf0a4a2aaa026caad0b2607c455b870f0dea459ca498aab11c23dcc9e3819680932ab40f88ab723ce2ad455886810092021403880bf154e08545554049a3ce2ad437a81f1156e29e426b91e7156a2ac434085f50cde2ab404a8aa70b26524c133875b11d22aac1cc83db0b6215b412682530142062c5529439070101163ca906e80771e54a1040398e1619cc3b440118e3e44740088238806b3bf478682a31d0d007e053801e805b01c40e540298d4e080a013c6f71dc900460b48010804b11148e6402384be067a010c20b2561005e2d582d8802b199c0624013a18e027a007c1270252179a005c01300163ad4007882f1d59004e0058eb5001e3ab408581490025003e010800f1e8a005475d85cf2872009c00585e1130206a479f817503ea0eb49b081a1073e2bca00ac00b1d6a043c010800f1e8a00542f08021001e3d140058eb51e8e01b42e78980802b00547a38021001e17847a240158fc21fb400a8e85002e3d0420c800f1e8a00840058eb50b9e011200bc00b1d6a043c0078f450042085c72e8091002e3d240ca817f0b0a173c7a54017801e3d142ed8020802b002c75a810f001e3d14049801500c6019402f80e101ca397478580170f763d0200bc00f1e8a00840b281291e9a156c3f388290fc204140058eb5002e3bec0118f43084a015406b8241279e3ba42fe86268047183410840178042003c7a2810502ca002c75a80491bd6206c11d84251e860f2c3d181e504420aec159807303990056049800b1d6a053c3f287cd0fc2043c010800f1e8a04140b2804925060a7400a8f0b02523d348988ee90482015421584251e82) (ReplayFast.packedGroup 6 0x8c01782612026512c0ba805701321854354805b051a07ac9a2862d239211f491d930f06820694053405ba89605d40e2805f04c603e400e820f278e0e7c47a9489112e1e1c58340498aee15ec0ab403da6c6007201cc39f0ebd00ae1a8870f0b52458c0368687005603bc390813909da012a015c5a9129d00662ee801880531a0c01c402589ea0092013d0d10eae004200ac5a90439004e996800b80160054009400b83e200a40f891d5010e2a04056800a802f016c544401383e2004c0f88017004e00a68ea80871505009e8ea8087150202b48b3401783e247540438a88802b054c009c1751519002e2d38048800707c40058003002647540fa8085073a025c044809d0ea2020c37b80a500860bdc04886812066185c8a4948911ea23cc379852707da083c44b901f011e1b3c013855b0a52016403f85b9026616e404e80850112020c0528043073a068403a84d70d1e029c34d945b00aa112c0d681a70892080404581210061004e3ce877500c1000e014800b002a005c387839d27e2018c175803d0dea004c1d7805d0d0e000c80590ab200623cc31b802b1f22411c1b8405d95c21d7c56f400383ea004c1d7800b002a005c1ce800304ba1a1c9e985ab257623dc3c486350d220dcc57f40178006011400b88c10025013626b8910808b1e5402b403d8006032400940158006004c064800300260b7c348800b03e22c3c1ce8ae3008a07d40268043002a2be430a88c7286e00f2026c2ed0dfa01ec85440158e162be4a23856d11e613cc00a8b00808b0e749e988f30f5200ee3ae8b00802707c40018013002f2c148ea807903e9004e0d080130dea002c387839b138223dc8478699060a02ac46882570d1245ec11788e1225e09ec333866d0c6a00ec57a8923124e16148ea81f515fe233c00b917502c207fc040403b8b22002c13d9413001600ec8ea81f48077148c13d86670cca2b7c270868f0b723f647bb907a80270684005827b0cce2c02001c0030f2a01aa001c01300d6002c04d879d00ae0e7400180bd01661a041d780991e762b849b4805c80272a34034801311c23dcc8198a86802701ac3ce8a891ed6004a005c00b0f3a002c01d911d00c100ee2bc800b80762b140f88ac90e1e002c55c80930dea3dac4708f73278e068455f8267009900ee0f88ac900162ae40498abb204a2afa005cac500162b243878abf01261bd401d8045157500ee0058ac9158a1c3c04986f526d2068403b8689007642aa022c6870b52481401dc6671581002e00585491575002e3ca84e10cea01ac08d868d007616cc02287550916028c005848b0f2a01ac3aa81e1088a4c5c2dd87da815b2a0c02a8593002501060208aee8157095c1d086890ef501ce03e800a80af475457e8af300ae23a40554057a11e1ed458584ed161e1c4c04c80850dea2c14a52866728da180c57383dd10122b647dc85930bee168c02b817300e614a4a3381a0814f135c0534079810a2c3c33380ad00f22b22056c0850dea1d5c130901315fa05cc8d084ed0bee238456c9055022e2b9c102847a80f302143338b0f234223a48478079034203245738b0b294a233a03cc08504de251403c8b0a815702143ae8b04814f16e40c540298af200a43c0405da3ce0172050d1e7040d021e8f38086813f479c17d409da3ce24e204dd1e70729025e8f38b0c812b479c5784093a3ce2b1a048d1e71611023e8f38ae4811b479c56b4089a3ce24f2042d1e71621020e8f38b0280470c04011406ba3ce01aa030d1e700c10206425877c80ff190c11340518ce20142009c01314f9001e7aa8edb0772001a03ed1e7072d01ee38a8b0680ef0e7c0dd400f8bda179c4a4864d02da003a03ac70f201623cc7c8836d05e2229408882b711ee208c8bd838d11a2066411788150c720b5c15788d701d6024c1a980e303be1fe43fd87c70fd63f0c8ac817f03ba0d1c0c0866b03fa09d2039c3af0d2e036c9aa81d70bca050400f80ae80db42b43be4067870e002a031c6f50ea218c446491a0807310fc1fa85a50eb222ba01ac039006901768ea805d0f2a2c4457d81f50b4e2b5c21e8ac7000a0bec1ce912711ee019c0318ae480cf0e7456b843d161224d454580c903425034581406383ba2a2c03181a128a62c0a031c691075e09741b98b0880bb1e5402e859315b22ae400282fb23aa07d42d3878915a101763ca8abf159e19b457e839d000a0bec37a86a115ed013605381f480730a9473c82a11cfd00ae0b581d90e1e1c9c3b8834d00ba00ac01c82d301ae42041e28847108a3e447b993c12066402c0d08687009a0ebc15f8a8706062b8427388a502e6019a01cc771005601740ec870f069a018c1e088451ee6402c343803927fa2aea01cc34d078221147b9870f20161e6c005867f025a010c01c80970ece1ada031c7710056013202ec77100560764387834d00ba4d8c0d093c711f61eb41e282d7074a475482c904b15062a040d585a71e79017602e81d90e1e1c9c1a686250782068442283a3227a3dcc031903307122c2202ec1d90ee20d340159162809b0d340ec916316064514584402b869a0174026802b06ba01b41ce8ac515820e7c0d08399280a083c81a81f880db0134015805d06ba0d341ce8ac523ce0e74034870f158e1bd499688e7112e1cb40fc8617158101a61ce8a7a80b72a0454386810176)) (q (ReplayFast.packedGroup 5 0x7c4007800d11c241544748b0f0dea004434784d70b72006400d8ad907aa02e200dc00303e2002400380670016003c58786f5001a23a4470905523aa004426b801903422bf40288b0a803316e4092401195e62bf43a58ae70f2e50a421f9457115e2b640d0817300dd003e0018009000e019c3ab83a50021003633781f1234222840028b0e800f00348ea8006801b01cc004c79d0089001e00180010f3a000c000933d15e6098433b82ff20261c7c1d28afd02e623bc585800702ae002430a813d09b62b9c00280a880131aec42484bd00522b9a003c629120500060f8944b02ea0e941308ff100120a0c8ea901302e60614146828f001a0684789820505fe1d5ca028f570d2204bc0f581c1034e048c00383b5000248ec010400da89605d4079805f001e003400c400f82ea09843ab8797116e1a3c011813a801b003402b8b0f15fa02147dc802d15b10036344801f0c6a00344199204801b1a243bc88fb0f5a23d444b809d012e02241cf86f906a204fc3c3822f1ef2006c0b04009a89605d48ea80f304c2404c0b9805f004a083c004800d003a003c00c944b008e10e400f8057161e2bf40428fb9115e2b644458143242d007e344877911ea23cc47d8897203e1eb4457805915f2247448f819d073e20cc09f8787045e3de4036801b8aba4eaa00cc04115e60e7c37c8351027e1a240b081390e4203bc025400f81e619fc347800f008202545798ae915b60e7c37c802a801f003c58780851616453c582400f8ef223dc479908f203e1ea40508833077a18d44578add15ee0e7c249400d84c2404c0c283a504c60b7c3488261028e444419793d480130984809818523aa3fc40ba87570f2e00240d0801f1e261a5c0f04009a89605d48ea87970916168c10780f304c2404c0c28ff1074a017c3ab826f0012006402b86770d1e045c9e3839f027623dc47d802310461eb4169931f05560efc0068351013e3982004c29d04c2404c8ea87570cee07cc26b8ccb116e003c00494490092069c00d402584c2404c0c2817523aa0bfc3ab81ed004a1e5c06981f2804b41341309013030a0bfc0f6803102ea0e947f88757004a19dca02813b003a00bc98f82e701ba00cc00c805703ee1abc06783d311722b4c046803915a100ce7818f5505523a62017d40527aa426c01a402585fe09840f683a5202641348ea8ff1037a04241a086d3289648ec956923d030a00c413087570cee04ec204804f004a05bc0be4025852a00940604001a09a0984809818500620bfc04c944b0cee1d5c02386b507a6177c00093d51fc200cc6dd948e804709848099059008e19dc01780230d6a50dc26b930e8047) (q (ReplayFast.packedGroup 4 0x23c2dc84d7001204c400c8099276e06840e1808c8017001c00080550cd617cc0f880850b4e1c5c21f8f1101aa23cc0d0901f14ee44aa004c3a5000e07c404285b909ae3d5400c8064800b001c0f8808500020154021807d00b2475404a803d20964f340b98097000a1e12000c003000e0004004933d01090026004826100021d5c00581f3022e112424e868f0cee1e7445b804f006e07ec26a82e50b0604640b290f68017001c02c800b0002023c05f84fb0129002e00280008013001c02c8001000a001c0009307010a02fc3ce8071012a023438b84ed0b4e3e5c44687ab211e23e442081a11326013430a808f119e0242003c003000e0024006879d00e20014005806700861bf40088013001e2b3c9f38adc802747540038ae903d2409456d40118f3a135c2dc8475006d003e0018009001a1e74005806700861bf40029475000d00368ea8003000e000400b40098012001c8ea803f000600345748af9265a23847b993c71e2206840078adc801b002400391d5007e000c0068041265a23847b98015278e2b6c0d0800f89ae0062006c009000e475401f866f0b4e00340d0868927ae014c580400d800e0024001826f05fe44ac0b9940111c2004c01d400984de000c3ce8073074a1e740138002800f07c4582800323aa002400380670016) (ReplayFast.packedGroup 1 0x5d400191d5000e0254003808303e200140038059010a169c38b82f9000201542f9866b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34807 : (runProg 6 (evenMask 217) (s34807,get4 s34807 0) p34807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h115 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34807 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z4592 u109 109),Z895,Z895⟩,⟨Z1802,(R (R Z5572 u114 114) u115 115),Z1802,Z1802⟩,⟨Z2580,Z6622,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z169 68),Z3727,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R Z4759 u78 78),Z1105,Z1105⟩,⟨Z1972,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1972,Z1972⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3966,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4891 u78 78) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2167 106),Z6134,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2973 121),(R Z7611 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z622 u15 15),Z4246,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨(R u112 Z2285 112),Z6382,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u115 115),(R (R Z4625 u109 109) u114 114),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u4 Z1838 4),(R Z5675 u115 115),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,Z6674,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3763,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R Z4782 u78 78),Z1134,Z1134⟩,⟨Z2008,Z5872,Z2008,Z2008⟩,⟨(R u120 Z2895 120),(R Z7094 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z436,(R (R Z4020 u78 78) u109 109),Z436,Z436⟩,⟨Z1337,Z5086,Z1337,Z1337⟩,⟨(R u106 Z2188 106),(R Z6194 u30 30),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3037 121),(R Z7686 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4310,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1568,Z5310,Z1568,Z1568⟩,⟨(R u106 Z2391 106),(R Z6446 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3318⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4681 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z5707,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2732 53),Z6725,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3808,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1169,(R (R Z4820 u78 78) u114 114),Z1169,Z1169⟩,⟨(R (R Z2051 u48 48) u56 56),Z6010,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2917 57),(R Z7401 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4045 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1388 91),Z5164,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2221,Z6258,Z2221,Z2221⟩,⟨Z3101,(R (R Z7747 u30 30) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z746 79),Z4477,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5388,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2481 112),Z6498,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z4707 u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1944,Z5750,Z1944,Z1944⟩,⟨(R u117 Z2751 117),Z6852,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1215 120),(R (R Z4854 u78 78) u115 115),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6074,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2937 121),Z7501,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1430 91),Z5223,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6322,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7831 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4518,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨(R u112 Z2498 112),(R Z6554 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z914 u114 114),(R Z4602 u115 115),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1816 u115 115),(R Z5580 u115 115),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2584,Z6634,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,(R Z4765 u78 78),Z1117,Z1117⟩,⟨Z1976,(R (R Z5829 u109 109) u115 115),Z1976,Z1976⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,(R Z3986 u78 78),Z387,Z387⟩,⟨Z1288,(R (R Z4896 u78 78) u115 115),Z1288,Z1288⟩,⟨(R u106 Z2176 106),Z6150,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2979 121),(R Z7644 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4258,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1533,Z5283,Z1533,Z1533⟩,⟨Z2318,(R Z6398 u64 64),Z2318,Z2318⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z4629 u109 109) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R (R Z5681 u109 109) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2709 120),(R Z6688 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3780,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R Z4788 u78 78),Z1146,Z1146⟩,⟨Z2013,Z5966,Z2013,Z2013⟩,⟨(R u120 Z2902 120),(R Z7127 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4028 u78 78) u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1370 91),(R Z5130 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2194,Z6214,Z2194,Z2194⟩,⟨Z3072,Z7697,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z734 79),(R Z4390 u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u79 Z1593 79),(R Z5355 u109 109),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2415,Z6458,Z2415,Z2415⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3616,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4686 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z5722,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z6746,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z291,Z3833,Z291,Z291⟩,⟨Z1177,(R Z4825 u78 78),Z1177,Z1177⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6026 u64 64),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2922 57),(R Z7433 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4122,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),(R Z5171 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2230,Z6274,Z2230,Z2230⟩,⟨Z3105,(R (R Z7765 u30 30) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z750 79),(R Z4490 u114 114),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,(R Z5394 u109 109),Z1659,Z1659⟩,⟨(R u112 Z2485 112),Z6514,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4723,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z5791 u109 109) u115 115),Z1954,Z1954⟩,⟨(R u53 Z2759 53),Z6871,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R (R Z4868 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6090,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2941 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4206,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5232,Z1447,Z1447⟩,⟨(R Z2267 u48 48),Z6338,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3205,(R Z7852 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u1 Z819 1),(R Z4524 u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1749 106),Z5540,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u112 Z2502 112),(R (R Z6567 u30 30) u64 64),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z4613,Z924,Z924⟩,⟨(R u4 Z1825 4),Z5654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,(R Z6650 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z180 1),Z3741,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1123,(R Z4770 u78 78),Z1123,Z1123⟩,⟨Z1986,(R Z5836 u109 109),Z1986,Z1986⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7021 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4001 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1311 u30 30),(R Z4903 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2180 106),(R Z6166 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3001 57),Z7660,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z657,(R Z4290 u114 114),Z657,Z657⟩,⟨(R Z1548 u96 96),(R Z5289 u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2348,(R Z6410 u30 30),Z2348,Z2348⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4641 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z5686 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R Z6700 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,Z3787,Z249,Z249⟩,⟨Z1154,(R (R Z4794 u78 78) u115 115),Z1154,Z1154⟩,⟨Z2024,Z5982,Z2024,Z2024⟩,⟨(R u120 Z2906 120),(R Z7144 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4037 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1375 91),Z5139,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,(R Z6230 u64 64),Z2207,Z2207⟩,⟨Z3087,(R Z7722 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z738 79),Z4410,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u91 Z1597 91),(R Z5365 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2432 112),Z6474,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4692 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1925,(R (R Z5727 u109 109) u115 115),Z1925,Z1925⟩,⟨(R u117 Z2742 117),Z6797,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3858,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1181,(R (R Z4843 u78 78) u114 114),Z1181,Z1181⟩,⟨Z2060,Z6038,Z2060,Z2060⟩,⟨(R u57 Z2929 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4154,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1407 32),(R Z5185 u115 115),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2237,Z6294,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7771,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4502,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1689 65),(R Z5407 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2490 112),(R Z6529 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨Z1962,(R Z5805 u114 114),Z1962,Z1962⟩,⟨(R u53 Z2763 53),(R Z6916 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z4874 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2102 57),Z6102,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z7538 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,Z4219,Z595,Z595⟩,⟨(R Z1471 u30 30),(R Z5250 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2274 112),Z6350,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨Z871,Z4545,Z871,Z871⟩,⟨Z1771,Z5556,Z1771,Z1771⟩,⟨(R u112 Z2506 112),Z6590,(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),Z4617,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1833 4),Z5660,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6662,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3753,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R (R Z4776 u78 78) u109 109),Z1127,Z1127⟩,⟨Z2001,(R Z5861 u114 114),Z2001,Z2001⟩,⟨(R u120 Z2891 120),(R Z7035 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4008 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z5072,Z1326,Z1326⟩,⟨(R u106 Z2184 106),Z6178,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3013 57),(R Z7672 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z665,Z4303,Z665,Z665⟩,⟨Z1553,(R Z5301 u114 114),Z1553,Z1553⟩,⟨Z2368,Z6430,Z2368,Z2368⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z4648 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5700 u115 115),Z1871,Z1871⟩,⟨(R u53 Z2726 53),(R Z6710 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3799,Z254,Z254⟩,⟨Z1161,(R Z4814 u78 78),Z1161,Z1161⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨(R u120 Z2910 120),(R Z7342 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4041 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1381 91),(R Z5157 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2215,Z6242,Z2215,Z2215⟩,⟨Z3097,(R Z7733 u30 30),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z742 79),Z4418,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1614 32),Z5372,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z6489 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3639,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R Z4702 u115 115),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1935,(R Z5741 u114 114),Z1935,Z1935⟩,⟨(R u117 Z2747 117),(R Z6839 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3862,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u32 Z1187 32),(R Z4848 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2065 112),Z6054,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2933 121),(R Z7467 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4170 u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1422 91),Z5199,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2241,(R Z6310 u30 30),Z2241,Z2241⟩,⟨Z3158,Z7805,Z3158,Z3158⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5523,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2494 112),(R Z6538 u30 30),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3696,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1100 u30 30),(R Z4752 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,(R Z5810 u115 115),Z1968,Z1968⟩,⟨(R u117 Z2787 117),Z6968,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R Z4880 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6118,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z7587 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z607,(R Z4234 u115 115),Z607,Z607⟩,⟨Z1479,Z5259,Z1479,Z1479⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6364 u30 30),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3232 u64 64)⟩,⟨⟨Z885,Z4552,Z885,Z885⟩,⟨Z1788,(R (R Z5561 u109 109) u115 115),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6606,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R Z4597 u114 114),Z901,Z901⟩,⟨Z1813,(R Z5575 u114 114),Z1813,Z1813⟩,⟨Z2581,(R Z6626 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z170 68),Z3729,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R (R Z4760 u78 78) u109 109),Z1113,Z1113⟩,⟨Z1973,(R (R Z5825 u109 109) u114 114),Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R Z6991 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3967,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4892 u78 78) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2169 106),Z6138,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7631 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z623 u15 15),Z4248,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1498,(R Z5277 u109 109),Z1498,Z1498⟩,⟨(R u112 Z2287 112),Z6386,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R Z4626 u109 109) u114 114),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5677,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z6678,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3775,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z4783 u78 78),Z1135,Z1135⟩,⟨Z2009,Z5954,Z2009,Z2009⟩,⟨(R u120 Z2898 120),(R Z7108 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z440,(R (R Z4025 u78 78) u114 114),Z440,Z440⟩,⟨Z1338,Z5087,Z1338,Z1338⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7687 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4312,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u91 Z1590 91),Z5311,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,(R Z6448 u64 64),Z2401,Z2401⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4682 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5717 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6734,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3809,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1172,(R (R Z4821 u78 78) u115 115),Z1172,Z1172⟩,⟨(R Z2052 u48 48),Z6014,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),Z7402,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4046 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1389 91),(R (R Z5166 u109 109) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨Z3102,(R (R Z7753 u30 30) u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z747 79),Z4478,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5389,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2482 112),Z6502,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R Z4708 u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z5751,Z1945,Z1945⟩,⟨(R u117 Z2752 117),Z6853,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1218 120),(R Z4856 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u112 Z2071 112),Z6078,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2938 121),(R Z7511 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4188,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1435,Z5224,Z1435,Z1435⟩,⟨(R (R Z2264 u42 42) u48 48),Z6326,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3183 u30 30),Z7837,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4519,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1736 u42 42),Z5533,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u112 Z2499 112),(R Z6558 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),(R Z4604 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u115 115),Z5584,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2585,Z6638,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3737,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1118,(R Z4766 u78 78),Z1118,Z1118⟩,⟨Z1977,(R (R Z5830 u109 109) u115 115),Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z7009,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3988 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R (R Z4897 u78 78) u115 115),Z1296,Z1296⟩,⟨(R u106 Z2177 106),Z6154,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7651 u30 30) u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z653,Z4266,Z653,Z653⟩,⟨Z1535,Z5284,Z1535,Z1535⟩,⟨Z2319,(R Z6400 u64 64),Z2319,Z2319⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z4630 u109 109) u115 115),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R (R Z5682 u109 109) u115 115),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2710 120),Z6690,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z225,Z3783,Z225,Z225⟩,⟨Z1150,(R Z4790 u78 78),Z1150,Z1150⟩,⟨Z2014,Z5970,Z2014,Z2014⟩,⟨(R u120 Z2903 120),(R Z7128 u30 30),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4029 u78 78) u115 115),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1372 91),Z5135,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2196,Z6218,Z2196,Z2196⟩,⟨(R Z3073 u64 64),Z7702,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4398 u114 114),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1594,Z5361,Z1594,Z1594⟩,⟨Z2418,Z6462,Z2418,Z2418⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4689 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z5723,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),Z6779,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3837,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1178,(R Z4838 u78 78),Z1178,Z1178⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6028 u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2926 57),Z7441,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4126,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1393 91),(R Z5180 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2233,Z6278,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7767 u30 30) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4492 u114 114),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u1 Z1663 1),(R Z5395 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2486 112),Z6518,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z4726,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,(R Z5793 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2760 53),Z6878,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R (R Z4870 u78 78) u114 114),Z1235,Z1235⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z7531,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4210,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1464,Z5233,Z1464,Z1464⟩,⟨(R (R Z2268 u42 42) u48 48),Z6342,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3206⟩,⟨⟨(R u65 Z840 65),(R Z4529 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),Z5541,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2503 112),(R (R Z6568 u30 30) u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),Z4614,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),(R Z5655 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R Z6652 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3742,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,(R Z4772 u78 78),Z1124,Z1124⟩,⟨Z1992,(R Z5837 u109 109),Z1992,Z1992⟩,⟨(R u117 Z2846 117),Z7023,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4002 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1314 u30 30),Z5064,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2181 106),(R Z6168 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3002 57),Z7661,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z659,(R Z4291 u114 114),Z659,Z659⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5290 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2356,Z6418,Z2356,Z2356⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨Z35,Z3586,Z35,Z35⟩,⟨(R u4 Z987 4),(R Z4642 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R (R Z5693 u114 114) u115 115),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z6702,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z250,Z3789,Z250,Z250⟩,⟨Z1156,(R Z4796 u78 78),Z1156,Z1156⟩,⟨Z2025,Z5986,Z2025,Z2025⟩,⟨(R u120 Z2907 120),(R Z7237 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4038 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1376 91),(R Z5140 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2210,(R Z6232 u64 64),Z2210,Z2210⟩,⟨Z3093,(R Z7729 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z739 79),Z4414,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5368 u115 115),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 Z2433 112),Z6478,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4698 u115 115),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1929,(R Z5729 u109 109),Z1929,Z1929⟩,⟨(R u117 Z2743 117),(R Z6805 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3859,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1182,(R (R Z4844 u78 78) u115 115),Z1182,Z1182⟩,⟨(R u112 Z2061 112),Z6042,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2930 121),Z7453,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4158 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1412 32),(R Z5186 u115 115),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2238,Z6298,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7793 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4503,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1692 65),(R Z5411 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2491 112),(R Z6530 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,Z4731,Z1095,Z1095⟩,⟨Z1963,(R Z5806 u114 114),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6940,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z4875 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6106,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2946,(R Z7545 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨(R Z1472 u30 30),Z5255,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2275 112),Z6354,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3228⟩,⟨⟨Z877,Z4546,Z877,Z877⟩,⟨Z1776,Z5557,Z1776,Z1776⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6594,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z945 91),Z4618,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1834 4),Z5661,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6666,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z206 65),Z3754,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R (R Z4778 u78 78) u114 114),Z1128,Z1128⟩,⟨Z2003,(R Z5862 u114 114),Z2003,Z2003⟩,⟨(R u120 Z2892 120),(R Z7036 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4016 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5077,Z1328,Z1328⟩,⟨(R u106 Z2185 106),Z6182,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3026 121),(R Z7677 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z667,Z4305,Z667,Z667⟩,⟨(R u32 Z1555 32),(R Z5302 u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6434,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4673 u114 114) u115 115),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z5701 u115 115),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),(R Z6712 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z258,Z3801,Z258,Z258⟩,⟨Z1162,(R Z4815 u78 78),Z1162,Z1162⟩,⟨Z2029,Z5998,Z2029,Z2029⟩,⟨(R u120 Z2911 120),(R (R Z7361 u30 30) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4042 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1384 91),(R Z5159 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2216,Z6246,Z2216,Z2216⟩,⟨Z3098,(R Z7737 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z743 79),Z4419,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1623 32),(R Z5382 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6490 u64 64),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3641,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R Z4704 u115 115),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R Z5742 u114 114),Z1937,Z1937⟩,⟨(R u117 Z2748 117),(R Z6842 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3864,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1190 32),(R Z4850 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u120 Z2066 120),Z6058,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2934 121),(R Z7487 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4178,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1423 91),(R Z5200 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z7812,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4509,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1706,(R Z5524 u109 109),Z1706,Z1706⟩,⟨(R u112 Z2495 112),(R Z6542 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1101 u30 30),(R Z4754 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1969,Z5814,Z1969,Z1969⟩,⟨(R u117 Z2788 117),(R Z6970 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R (R Z4881 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6122,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z609,(R Z4236 u115 115),Z609,Z609⟩,⟨Z1481,(R Z5260 u109 109),Z1481,Z1481⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6370,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z887,(R Z4589 u109 109),Z887,Z887⟩,⟨Z1789,(R Z5563 u109 109),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6610,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z911,(R Z4598 u114 114),Z911,Z911⟩,⟨(R Z1814 u115 115),(R Z5576 u114 114),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2582,(R Z6628 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z171 68),Z3732,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z4762 u78 78) u114 114),Z1114,Z1114⟩,⟨Z1974,(R (R Z5826 u109 109) u114 114),Z1974,Z1974⟩,⟨(R u53 Z2819 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3982 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z4893 u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2173 106),Z6142,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2976 121),Z7640,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4250,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1499,(R Z5280 u115 115),Z1499,Z1499⟩,⟨Z2299,Z6390,Z2299,Z2299⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4627 u109 109) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5678,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2691 u56 56),Z6682,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z214 65),Z3776,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R Z4785 u78 78),Z1137,Z1137⟩,⟨Z2010,Z5958,Z2010,Z2010⟩,⟨(R u120 Z2899 120),Z7114,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z452,(R (R Z4026 u78 78) u114 114),Z452,Z452⟩,⟨Z1339,(R Z5109 u114 114),Z1339,Z1339⟩,⟨Z2190,Z6206,Z2190,Z2190⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7688 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4374,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5312,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,Z3323⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨(R u68 Z1012 68),(R Z4683 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5719 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6736,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3823,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1175,(R Z4823 u78 78),Z1175,Z1175⟩,⟨(R Z2053 u56 56),Z6018,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2920 57),(R Z7410 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4047 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1390 91),(R (R Z5167 u109 109) u115 115),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2224,Z6266,Z2224,Z2224⟩,⟨Z3103,(R (R Z7758 u30 30) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u79 Z748 79),(R Z4482 u109 109),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5391 u109 109) u114 114),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 Z2483 112),Z6506,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4721,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,Z5752,Z1948,Z1948⟩,⟨Z2753,(R Z6855 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1221 120),(R Z4857 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2072 120),Z6082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2939 121),(R Z7512 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4190,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1436,Z5226,Z1436,Z1436⟩,⟨(R (R Z2265 u42 42) u48 48),Z6330,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3200,(R Z7841 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z811,Z4520,Z811,Z811⟩,⟨(R Z1738 u42 42),(R Z5534 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u112 Z2500 112),(R Z6562 u30 30),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z916 u114 114),Z4610,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1818,Z5585,Z1818,Z1818⟩,⟨Z2623,Z6642,Z2623,Z2623⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨Z1119,(R Z4767 u78 78),Z1119,Z1119⟩,⟨Z1982,(R (R Z5831 u109 109) u115 115),Z1982,Z1982⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7015 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3993 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z4901 u78 78),Z1302,Z1302⟩,⟨(R u106 Z2178 106),Z6158,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,Z7657,Z2999,Z2999⟩⟩,⟨⟨Z654,Z4278,Z654,Z654⟩,⟨Z1544,(R (R Z5286 u109 109) u114 114),Z1544,Z1544⟩,⟨Z2320,Z6402,Z2320,Z2320⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4637 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5684 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2716 u114 114) u115 115),Z6694,(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩⟩,⟨⟨Z228,Z3784,Z228,Z228⟩,⟨Z1151,(R (R Z4791 u78 78) u109 109),Z1151,Z1151⟩,⟨Z2016,Z5974,Z2016,Z2016⟩,⟨(R u120 Z2904 120),(R (R Z7136 u30 30) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4030 u78 78) u115 115),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1373 91),Z5136,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,Z6222,Z2198,Z2198⟩,⟨(R Z3074 u64 64),(R Z7704 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4402 u115 115),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1595 79),Z5362,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6466,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4690 u114 114),Z1023,Z1023⟩,⟨(R Z1919 u109 109),Z5724,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2740 117),Z6787,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3841,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1179,(R Z4840 u78 78),Z1179,Z1179⟩,⟨(R u112 Z2058 112),Z6030,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2927 57),(R Z7443 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4134,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R Z5181 u114 114),Z1394,Z1394⟩,⟨Z2235,Z6282,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7768 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4494 u115 115),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u1 Z1666 1),(R Z5396 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2487 112),Z6522,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1070,Z4728,Z1070,Z1070⟩,⟨Z1959,(R Z5794 u109 109),Z1959,Z1959⟩,⟨(R u53 Z2761 53),Z6893,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z4871 u78 78) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z6098 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z7533,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4217,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1469 u30 30),Z5234,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6346 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3207⟩,⟨⟨Z859,(R Z4534 u115 115),Z859,Z859⟩,⟨Z1765,(R Z5551 u109 109),Z1765,Z1765⟩,⟨(R u112 Z2504 112),Z6570,(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z4615,Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5657 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6654,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z187 1),Z3745,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1125,(R Z4773 u78 78),Z1125,Z1125⟩,⟨Z1995,(R (R Z5855 u114 114) u115 115),Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R Z7026 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4004 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z5067 u114 114),Z1317,Z1317⟩,⟨(R u106 Z2182 106),Z6170,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3010 57),Z7663,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z661,(R Z4294 u115 115),Z661,Z661⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5291 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2357,Z6422,Z2357,Z2357⟩,(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3587,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4644 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5696 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R Z6706 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3794,Z251,Z251⟩,⟨Z1158,(R Z4797 u78 78),Z1158,Z1158⟩,⟨Z2026,(R Z5990 u30 30),Z2026,Z2026⟩,⟨(R u120 Z2908 120),(R (R Z7256 u30 30) u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4039 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z5146,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2212,Z6234,Z2212,Z2212⟩,⟨Z3095,(R Z7731 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z740 79),Z4416,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 Z1611 32),Z5370,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6482,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3635,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4699 u115 115),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1931,(R Z5730 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2744 117),(R Z6828 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3860,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1183,(R Z4846 u78 78),Z1183,Z1183⟩,⟨(R u120 Z2062 120),Z6046,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2931 121),Z7458,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4166 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1413 32),Z5191,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2239,Z6302,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7795 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4504,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u65 Z1698 65),Z5416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2492 112),(R Z6532 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1097 u30 30),Z4732,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,(R Z5808 u115 115),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6958 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1256 u27 27),(R (R (R Z4877 u78 78) u109 109) u114 114),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6110,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),Z7575,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,(R Z4222 u109 109),Z605,Z605⟩,⟨Z1473,Z5256,Z1473,Z1473⟩,⟨Z2278,Z6358,Z2278,Z2278⟩,Z3230⟩,⟨⟨Z879,Z4548,Z879,Z879⟩,⟨Z1782,Z5558,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6600 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z948 91),Z4619,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1836 4),Z5662,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,(R Z6670 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z207 65),Z3756,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z4779 u78 78) u115 115),Z1129,Z1129⟩,⟨Z2005,(R Z5867 u115 115),Z2005,Z2005⟩,⟨(R u120 Z2893 120),Z7074,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4017 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R Z5080 u109 109),Z1331,Z1331⟩,⟨(R u106 Z2186 106),Z6186,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3028 121),(R Z7681 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z670,Z4306,Z670,Z670⟩,⟨(R u32 Z1557 32),(R Z5305 u115 115),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6438,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4674 u114 114) u115 115),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z5705,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z264,Z3803,Z264,Z264⟩,⟨Z1163,(R Z4817 u78 78),Z1163,Z1163⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z7369 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4043 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1386 91),(R Z5160 u115 115),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2219,Z6250,Z2219,Z2219⟩,⟨Z3099,(R Z7738 u30 30),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z744 79),Z4470,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5385 u115 115),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u79 Z2445 79),(R Z6492 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1053 117),(R Z4705 u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1939,(R Z5745 u115 115),Z1939,Z1939⟩,⟨(R u117 Z2749 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨(R Z1205 u56 56),(R (R Z4851 u78 78) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2067 112),(R Z6062 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2935 121),Z7492,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4181,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1424 91),Z5206,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2250,Z6318,Z2250,Z2250⟩,⟨(R (R Z3180 u30 30) u64 64),Z7819,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u32 Z772 32),Z4510,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1712,(R Z5526 u114 114),Z1712,Z1712⟩,⟨(R u112 Z2496 112),(R Z6546 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1102 u30 30),(R Z4756 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1970,Z5815,Z1970,Z1970⟩,⟨(R u117 Z2789 117),Z6974,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3950 u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z4882 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2164 106),Z6126,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2953 57),Z7602,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,Z4242,Z619,Z619⟩,⟨Z1495,Z5265,Z1495,Z1495⟩,⟨(R u106 Z2282 106),Z6374,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3234 u64 64)⟩,⟨⟨Z888,(R Z4590 u109 109),Z888,Z888⟩,⟨Z1790,(R Z5564 u109 109),Z1790,Z1790⟩,⟨Z2576,Z6614,Z2576,Z2576⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u114 114),(R Z4600 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1815 u115 115),(R Z5579 u115 115),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2583,Z6630,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,(R (R Z4763 u78 78) u115 115),Z1116,Z1116⟩,⟨Z1975,(R (R Z5827 u109 109) u114 114),Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z7006,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3984 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z4895 u78 78) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2175 106),Z6146,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7642 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4252,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1531,Z5282,Z1531,Z1531⟩,⟨Z2316,Z6394,Z2316,Z2316⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z4628 u109 109) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5679,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2692 u56 56),(R Z6686 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z218 65),Z3778,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1140,(R Z4787 u78 78),Z1140,Z1140⟩,⟨Z2012,Z5962,Z2012,Z2012⟩,⟨(R u120 Z2900 120),(R Z7117 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z461,(R (R Z4027 u78 78) u114 114),Z461,Z461⟩,⟨(R u91 Z1368 91),Z5114,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2191,Z6210,Z2191,Z2191⟩,⟨Z3052,(R (R Z7696 u30 30) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z733 79),Z4386,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 Z1592 91),Z5339,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2413,(R Z6454 u30 30),Z2413,Z2413⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4685 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R Z5720 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6740,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨Z1176,(R Z4824 u78 78),Z1176,Z1176⟩,⟨(R (R Z2054 u48 48) u56 56),Z6022,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2921 57),Z7431,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R Z4048 u78 78),Z546,Z546⟩,⟨(R u91 Z1391 91),(R Z5170 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2225,Z6270,Z2225,Z2225⟩,⟨Z3104,(R (R Z7762 u30 30) u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u79 Z749 79),(R Z4489 u114 114),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5392 u109 109) u115 115),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u112 Z2484 112),Z6510,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z4722,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,(R (R Z5790 u109 109) u114 114),Z1949,Z1949⟩,⟨(R u53 Z2758 53),Z6860,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1224 120),(R Z4858 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6086,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z2940 121),(R Z7521 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4198,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1446 u96 96),(R Z5227 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2266 u42 42),Z6334,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3204,(R Z7847 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z814 1),(R Z4522 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z5539,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u112 Z2501 112),(R (R Z6566 u30 30) u64 64),(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z4612,Z917,Z917⟩,⟨(R u4 Z1822 4),Z5586,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6646,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1120,(R Z4768 u78 78),Z1120,Z1120⟩,⟨Z1984,(R Z5835 u109 109),Z1984,Z1984⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7018,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3996 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),(R Z4902 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2179 106),Z6162,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3000 57),(R Z7659 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z656,(R Z4282 u109 109),Z656,Z656⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5287 u109 109) u115 115),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2321,Z6406,Z2321,Z2321⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4638 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z5685 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z6698 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,Z3786,Z248,Z248⟩,⟨Z1153,(R (R Z4793 u78 78) u114 114),Z1153,Z1153⟩,⟨Z2021,Z5978,Z2021,Z2021⟩,⟨(R u120 Z2905 120),Z7137,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4032 u78 78) u115 115),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1374 91),Z5137,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2200,Z6226,Z2200,Z2200⟩,⟨(R Z3075 u64 64),(R Z7711 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4404 u115 115),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5364,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6470,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3623,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4691 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R (R Z5726 u109 109) u114 114),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R Z6796 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z304,Z3854,Z304,Z304⟩,⟨Z1180,(R (R Z4841 u78 78) u109 109),Z1180,Z1180⟩,⟨(R u120 Z2059 120),Z6034,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2928 57),(R Z7444 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4142,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1405 32),(R Z5182 u114 114),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7770,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4496 u115 115),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1680,(R Z5405 u114 114),Z1680,Z1680⟩,⟨(R u112 Z2489 112),Z6526,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,Z4729,Z1076,Z1076⟩,⟨Z1961,(R Z5795 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2762 53),(R Z6900 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),(R Z4873 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R Z6100 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),Z7534,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4218,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u30 30),Z5249,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2271 106),(R Z6348 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3209⟩,⟨⟨Z864,Z4542,Z864,Z864⟩,⟨Z1770,(R Z5554 u115 115),Z1770,Z1770⟩,⟨(R u112 Z2505 112),Z6586,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),Z4616,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),(R Z5658 u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6658,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z193 1),Z3749,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1126,(R Z4775 u78 78),Z1126,Z1126⟩,⟨Z1998,(R (R Z5856 u114 114) u115 115),Z1998,Z1998⟩,⟨(R u117 Z2848 117),(R Z7030 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4005 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,Z5071,Z1325,Z1325⟩,⟨(R u106 Z2183 106),Z6174,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3011 57),(R Z7666 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,Z4302,Z663,Z663⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5298 u114 114) u115 115),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2358,Z6426,Z2358,Z2358⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4646 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,(R Z5697 u114 114),Z1865,Z1865⟩,⟨(R u53 Z2725 53),(R Z6708 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z253,Z3795,Z253,Z253⟩,⟨Z1160,(R Z4798 u78 78),Z1160,Z1160⟩,⟨Z2027,Z5993,Z2027,Z2027⟩,⟨(R u120 Z2909 120),Z7274,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z493,(R Z4040 u78 78),Z493,Z493⟩,⟨(R u91 Z1379 91),Z5147,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2214,Z6238,Z2214,Z2214⟩,⟨Z3096,(R Z7732 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z741 79),Z4417,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 Z1612 32),Z5371,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2435 112),Z6486,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3637,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R Z4701 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,(R Z5731 u109 109),Z1933,Z1933⟩,⟨(R u117 Z2745 117),(R Z6838 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3861,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1184 32),(R Z4847 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6050,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z2932 121),(R Z7460 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4168 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1418 u27 27),Z5192,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2240,Z6306,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7800,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4505,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2493 112),(R Z6534 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3692,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1098 u30 30),(R Z4751 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,(R Z5809 u115 115),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6966,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4878 u78 78) u109 109) u115 115),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6114,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R Z7577 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z606,(R Z4230 u114 114),Z606,Z606⟩,⟨Z1476,Z5257,Z1476,Z1476⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6362 u30 30),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3231⟩,⟨⟨Z882,Z4550,Z882,Z882⟩,⟨Z1787,(R (R Z5560 u109 109) u114 114),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6602,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),Z4620,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1837 4),(R Z5672 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,(R Z6672 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z208 65),Z3757,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1130,(R Z4781 u78 78),Z1130,Z1130⟩,⟨Z2007,(R Z5868 u115 115),Z2007,Z2007⟩,⟨(R u120 Z2894 120),Z7086,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4019 u78 78) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5082 u114 114),Z1336,Z1336⟩,⟨(R u106 Z2187 106),Z6190,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7684 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z676 u30 30),Z4308,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u32 Z1562 32),(R Z5306 u115 115),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6442,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4676 u114 114) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z5706,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z6723,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3806,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1165,(R (R Z4818 u78 78) u109 109),Z1165,Z1165⟩,⟨Z2031,Z6006,Z2031,Z2031⟩,⟨(R u57 Z2916 57),Z7399,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4044 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1387 91),Z5163,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2220,(R Z6254 u30 30),Z2220,Z2220⟩,⟨Z3100,(R (R Z7740 u30 30) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z745 79),Z4472,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5387,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u79 Z2447 79),(R Z6494 u30 30),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3644,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1056 117),(R Z4706 u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z5746 u115 115),Z1942,Z1942⟩,⟨(R u117 Z2750 117),Z6848,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u120 Z1212 120),(R (R Z4853 u78 78) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2068 120),Z6070,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2936 121),(R Z7500 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1429 91),Z5207,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2252,Z6319,Z2252,Z2252⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7822 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4517,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R Z1734 u42 42),Z5530,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u112 Z2497 112),(R Z6550 u30 30),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,(R Z4757 u78 78),Z1104,Z1104⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨Z2806,Z6979,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R Z3954 u115 115),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4889 u78 78) u114 114) u115 115),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2166 106),(R Z6130 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2955 57),(R Z7604 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4245,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1496,Z5266,Z1496,Z1496⟩,⟨(R u106 Z2284 106),Z6378,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3235 u64 64)⟩,⟨⟨Z891,(R Z4591 u109 109),Z891,Z891⟩,⟨Z1796,(R Z5565 u109 109),Z1796,Z1796⟩,⟨Z2579,Z6618,Z2579,Z2579⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34807 ok34807)
