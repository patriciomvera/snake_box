import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s19378 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449620) (lf 286725) (lf 286725)) (node (lf 16174686381) (lf 6936804511016068513804) (lf 16174686381) (lf 16174686381)) (node (lf 69825364418639) (lf 990906280519008326) (lf 69825364418639) (lf 69825364418639)) (lf 3514795)) (node (node (lf 927820697673220230) (lf 1135039055815180400) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1564855) (lf 990900779202691086) (lf 1564855) (lf 1564855)) (lf 9076870067985174806694) (lf 14362001413)) (node (node (lf 270349) (lf 1044959918186889238) (lf 270349) (lf 270349)) (node (lf 15638012101) (lf 990910675210141716) (lf 15638012101) (lf 15638012101)) (lf 7584161873) (lf 131953878499380)) (node (node (lf 3825606697) (lf 1022439173955239998) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353743) (lf 8191291205416773091360) (lf 132506252353743) (lf 132506252353743)) (lf 1148555360443547838) (lf 139650460008532))) (node (node (node (lf 1155205) (lf 123159664394326) (lf 1155205) (lf 1155205)) (node (lf 93091568025198314593337380) (lf 990906276626694156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332690018337) (lf 3473789)) (node (node (lf 10805715085) (lf 1022431474018287628) (lf 10805715085) (lf 10805715085)) (node (lf 104466222612640) (lf 990874391325884436) (lf 104466222612640) (lf 104466222612640)) (lf 8855486620552901755048) (lf 1080989262411497479)) (node (node (lf 6375612431) (lf 1044959918857977888) (lf 6375612431) (lf 6375612431)) (node (lf 121510062301381) (lf 6936714444521079078934) (lf 121510062301381) (lf 121510062301381)) (lf 2007219) (lf 1144037459110920244)) (node (node (lf 1400995) (lf 1022439175163199568) (lf 1400995) (lf 1400995)) (node (lf 14430134419) (lf 7969840206738331500580) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 131953878564976))) (node (node (node (lf 1187975) (lf 15033368672) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 7305586271203111387150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709890896033) (lf 131950321729588)) (node (node (lf 10201768068) (lf 1022431474152505358) (lf 10201768068) (lf 10201768068)) (node (lf 1026930679425286276) (lf 6789149498030877360148) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859755) (lf 102266124533804)) (node (node (lf 123156108083344) (lf 1022425978204897318) (lf 123156108083344) (lf 123156108083344)) (node (lf 52232238784527) (lf 8191210135125922136086) (lf 52232238784527) (lf 52232238784527)) (lf 7852433461) (lf 1144016572148334646)) (node (node (lf 103915460010125) (lf 6789068428839538032652) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976533143) (lf 8560289146082511536176) (lf 122609976533143) (lf 122609976533143)) (lf 3211569) (lf 13691191372))) (node (node (node (lf 11476770955) (lf 9298240000213807661152) (lf 11476770955) (lf 11476770955)) (node (lf 1126004372998078634) (lf 7010555459613533536270) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 107598678076773038304280612) (lf 112159246712908)) (node (node (lf 3825410069) (lf 1022435872601735188) (lf 3825410069) (lf 3825410069)) (node (lf 4899528773) (lf 7674692292762348781588) (lf 4899528773) (lf 4899528773)) (lf 16980484301) (lf 139649520484396)) (node (node (lf 1368103) (lf 1022435875017654328) (lf 1368103) (lf 1368103)) (node (lf 8781587041621250719886) (lf 8560081971703559094304) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1024123) (lf 1035927977907241014)) (node (node (lf 12819161231) (lf 6493974566855176880140) (lf 12819161231) (lf 12819161231)) (node (lf 123159866687688) (lf 990899682778054716) (lf 123159866687688) (lf 123159866687688)) (lf 3211591) (lf 138552290541646)))) (node (node (node (node (lf 1204359) (lf 1144037459110920276) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 7674692288364302270476) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 990910679236673616) (lf 123710025162959) (lf 123710025162959)) (lf 3539301)) (node (node (lf 3288473615) (lf 1022395190134030348) (lf 3288473615) (lf 3288473615)) (node (lf 17114325175) (lf 990910674807488526) (lf 17114325175) (lf 17114325175)) (lf 57731273498697) (lf 1035945571099918422)) (node (node (lf 499725) (lf 1022418281220735008) (lf 499725) (lf 499725)) (node (lf 5302231115) (lf 1044956069761974292) (lf 5302231115) (lf 5302231115)) (lf 132506789224625) (lf 125351037141044)) (node (node (lf 11879653543) (lf 1022431477776384068) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353741) (lf 999920074293493792) (lf 132506252353741) (lf 132506252353741)) (lf 8523849841) (lf 15302344804))) (node (node (node (lf 122887) (lf 139652339056726) (lf 122887) (lf 122887)) (node (lf 34638441930775) (lf 999920072951316492) (lf 34638441930775) (lf 34638441930775)) (lf 6510288977) (lf 102266125197356)) (node (node (lf 14027071633) (lf 1022439170599796748) (lf 14027071633) (lf 14027071633)) (node (lf 4765294659) (lf 6936696429023057936404) (lf 4765294659) (lf 4765294659)) (lf 893027) (lf 1135039056419192944)) (node (node (lf 516111) (lf 1022420480512458788) (lf 516111) (lf 516111)) (node (lf 130306155323533) (lf 8191147084731138834454) (lf 130306155323533) (lf 130306155323533)) (lf 2056419) (lf 1080990361923141684)) (node (node (lf 1417261) (lf 1044959922616074328) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 6789194543922755797030) (lf 52232775721031) (lf 52232775721031)) (lf 3162391) (lf 139650460008568))) (node (node (node (lf 1187973) (lf 139653278580836) (lf 1187973) (lf 1187973)) (node (lf 66524279136309) (lf 8191029986742780477454) (lf 66524279136309) (lf 66524279136309)) (lf 1013431976714764448) (lf 1144014369836744758)) (node (node (lf 118207768879251) (lf 1022439170734014478) (lf 118207768879251) (lf 118207768879251)) (node (lf 56630687948871) (lf 7674638249566820237332) (lf 56630687948871) (lf 56630687948871)) (lf 8389501029) (lf 9371765739143089799212)) (node (node (lf 12013838499) (lf 1044959919260631078) (lf 12013838499) (lf 12013838499)) (node (lf 122609573945543) (lf 990906277297782806) (lf 122609573945543) (lf 122609573945543)) (lf 8121147447) (lf 963870383869182006)) (node (node (lf 8707655931444491223180) (lf 7305577262904345001996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571222) (lf 7969840217733447778360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424565) (lf 8855473095452583051340))) (node (node (node (lf 909820592747806859) (lf 9298194966416557129828) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8389107765) (lf 990893082621181966) (lf 8389107765) (lf 8389107765)) (lf 128108474179749) (lf 13825531982)) (node (node (lf 5973155865) (lf 1044959918052671508) (lf 5973155865) (lf 5973155865)) (node (lf 5436416069) (lf 8560136008302017871892) (lf 5436416069) (lf 5436416069)) (lf 7584211023) (lf 1135001672419835948)) (node (node (lf 10847144912192706764806) (lf 1022421581634715708) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1712209) (lf 990895282852429856) (lf 1712209) (lf 1712209)) (lf 2072701) (lf 1135007169977974838)) (node (node (lf 1071953479747289230) (lf 7674566187574735667212) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1008925627905540248) (lf 8560181066288524214332) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3440973) (lf 1026933972792016974)))) (node (node (node (node (lf 1597579) (lf 1080990361923141716) (lf 1597579) (lf 1597579)) (node (lf 12282388627) (lf 8560136003903971360780) (lf 12282388627) (lf 12282388627)) (node (lf 123160269340878) (lf 8560289163674697580624) (lf 123160269340878) (lf 123160269340878)) (lf 3482023)) (node (node (lf 5435957261) (lf 1022407284762116108) (lf 5435957261) (lf 5435957261)) (node (lf 12819308721) (lf 8560289127390813863950) (lf 12819308721) (lf 12819308721)) (lf 108807751456828358694338600) (lf 15301910628)) (node (node (lf 4093812749) (lf 1022424878290599968) (lf 4093812749) (lf 4093812749)) (node (lf 13893197963) (lf 7231844335302459260950) (lf 13893197963) (lf 13893197963)) (lf 1085498367919390896) (lf 117655797940276)) (node (node (lf 12416524453) (lf 1044959921273897028) (lf 12416524453) (lf 12416524453)) (node (lf 8855446076609906966728) (lf 8560081973902582349860) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523751521) (lf 16912957564))) (node (node (node (lf 1171591) (lf 9298167937122211463254) (lf 1171591) (lf 1171591)) (node (lf 105015777091751) (lf 6936642382528994508814) (lf 105015777091751) (lf 105015777091751)) (lf 123710025212121) (lf 94566053412871)) (node (node (lf 14161191059) (lf 1022405085873045518) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 990879888884105236) (lf 1613893) (lf 1613893)) (lf 2056429) (lf 1144046255204073479)) (node (node (lf 6375530511) (lf 1022435873675477028) (lf 6375530511) (lf 6375530511)) (node (lf 8117504253868195217548) (lf 7010609507207108591638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1728691) (lf 1144046255204073524)) (node (node (lf 90673421238057828838834188) (lf 1044959923018727518) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151126) (lf 7010609516003201613862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231) (lf 963882476215369804))) (node (node (node (lf 1253521) (lf 16912449656) (lf 1253521) (lf 1253521)) (node (lf 11511308765289616048152) (lf 7674566188674247294990) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 843875) (lf 1523847)) (node (node (lf 963870386017198214) (lf 1022407285298987028) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 127008023060679) (lf 7010591491709087449108) (lf 127008023060679) (lf 127008023060679)) (lf 7315497005) (lf 102266125090860)) (node (node (lf 88253503491431971867082756) (lf 1022431476434206768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609573945487) (lf 8191327228716233981974) (lf 122609573945487) (lf 122609573945487)) (lf 17114783927) (lf 138550679928886)) (node (node (lf 11879669903) (lf 8191020978444014092300) (lf 11879669903) (lf 11879669903)) (node (lf 53332287348821) (lf 7969849224932702535736) (lf 53332287348821) (lf 53332287348821)) (lf 3178809) (lf 117661569302606))) (node (node (node (lf 774698310208405636) (lf 1135032458745413732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 139100906021037) (lf 7969840194643703595022) (lf 139100906021037) (lf 139100906021037)) (lf 1892455) (lf 1106004)) (node (node (lf 14563877015) (lf 1022413882503069718) (lf 14563877015) (lf 14563877015)) (node (lf 7047094345) (lf 8191210134026410508308) (lf 7047094345) (lf 7047094345)) (lf 1974511) (lf 100061195714612)) (node (node (lf 1384489) (lf 124809335242812) (lf 1384489) (lf 1384489)) (node (lf 101553310987325458780586000) (lf 8191210140623480274976) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1139548161054703836) (lf 1026932877709574220)) (node (node (lf 1369155862660448272) (lf 8560009903114404757516) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16913268957) (lf 8191327249606954909756) (lf 16913268957) (lf 16913268957)) (lf 3342673) (lf 1135020364117508174)))) (node (node (node (node (lf 106501) (lf 1144046255204073556) (lf 106501) (lf 106501)) (node (lf 33538930286629) (lf 8191210129628363997196) (lf 33538930286629) (lf 33538930286629)) (lf 139652943757518) (lf 3187075)) (node (node (lf 9731956877) (lf 1022420478901846028) (lf 9731956877) (lf 9731956877)) (node (lf 12685090977) (lf 6789077440436839301140) (lf 12685090977) (lf 12685090977)) (lf 132506789388489) (lf 17046757502)) (node (node (lf 778273) (lf 124809335013408) (lf 778273) (lf 778273)) (node (lf 12249124497688531386380) (lf 990879889018322966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023669) (lf 17046683700)) (node (node (lf 15637881001) (lf 1022439174492110918) (lf 15637881001) (lf 15637881001)) (node (lf 8855446076609906933904) (lf 990893084097576996) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8121098337) (lf 1144037463137697888))) (node (node (node (lf 204817) (lf 8855473100950141190230) (lf 204817) (lf 204817)) (node (lf 135802102669463) (lf 6493929531958414721038) (lf 135802102669463) (lf 135802102669463)) (lf 123710025179297) (lf 12483338292)) (node (node (lf 1220629) (lf 1022418280012775438) (lf 1220629) (lf 1220629)) (node (lf 97926681115941660810297348) (lf 7010501419716539875348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056431) (lf 139646903238776)) (node (node (lf 794657) (lf 1022413883576811558) (lf 794657) (lf 794657)) (node (lf 8707854109071898083468) (lf 8191201127926667378710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566549) (lf 918836590779400246)) (node (node (lf 103915728511141) (lf 990869992742436876) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610110881943) (lf 990900781484392496) (lf 122610110881943) (lf 122610110881943)) (lf 3211559) (lf 112158239785036))) (node (node (node (lf 1646745) (lf 8855464099248444571744) (lf 1646745) (lf 1646745)) (node (lf 9224227824150620029098) (lf 8560009904213916385294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1859747) (lf 138550948438140)) (node (node (lf 2214797335) (lf 1022421578950361108) (lf 2214797335) (lf 2214797335)) (node (lf 8486430125394151096454) (lf 990893083023835156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177901) (lf 94566053740588)) (node (node (lf 8412490009117514285188) (lf 1022420481854636088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 122609439662223) (lf 990883188224344096) (lf 122609439662223) (lf 122609439662223)) (lf 8121032793) (lf 9371954895824997842998)) (node (node (lf 16040468623) (lf 7010438364923710062604) (lf 16040468623) (lf 16040468623)) (node (lf 103971162662587912732344344) (lf 990906279579484216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195205) (lf 963883578008715342))) (node (node (node (lf 1171471) (lf 9298240003512342544486) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 7674701296663068655630) (lf 8523341879) (lf 8523341879)) (lf 135805324288167) (lf 8926462036)) (node (node (lf 12416458905) (lf 1022431474689376278) (lf 12416458905) (lf 12416458905)) (node (lf 14564270279) (lf 990900779605344276) (lf 14564270279) (lf 14564270279)) (lf 17114718415) (lf 12482936884)) (node (node (lf 7046766631) (lf 1022424880303865918) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573325) (lf 990900780410650656) (lf 123709085573325) (lf 123709085573325)) (lf 8523604031) (lf 1523796)) (node (node (lf 1450153) (lf 6936768482219049484300) (lf 1450153) (lf 1450153)) (node (lf 1826911) (lf 8191327250706466537534) (lf 1826911) (lf 1826911)) (lf 3424599) (lf 1035945568885194836))))) (node (node (node (node (node (lf 548899) (lf 17046683732) (lf 548899) (lf 548899)) (node (lf 132503030833297) (lf 7010591487311040937996) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376054863) (lf 990910678565584966) (lf 6376054863) (lf 6376054863)) (lf 3424613)) (node (node (lf 1187857) (lf 1144046255204139120) (lf 1187857) (lf 1187857)) (node (lf 17114325175) (lf 8191246159524894654478) (lf 17114325175) (lf 17114325175)) (lf 1908841) (lf 14362402902)) (node (node (lf 499745) (lf 1022407286104293408) (lf 499745) (lf 499745)) (node (lf 14564335817) (lf 8191327227616722354196) (lf 14564335817) (lf 14564335817)) (lf 7584161841) (lf 138550948364340)) (node (node (lf 7046832169) (lf 1130525565012131902) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573265) (lf 8560226086891635212320) (lf 123709085573265) (lf 123709085573265)) (lf 1148555359906676926) (lf 14362820694))) (node (node (node (lf 1220741) (lf 131955757547606) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337364) (lf 8560226075896518934540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510338129) (lf 3383707)) (node (node (lf 11879456909) (lf 1022435872064864268) (lf 11879456909) (lf 11879456909)) (node (lf 104466222547104) (lf 8191029990041315360788) (lf 104466222547104) (lf 104466222547104)) (lf 1049465172316979368) (lf 1080989263955099748)) (node (node (lf 188431) (lf 1022408385884373028) (lf 188431) (lf 188431)) (node (lf 114912724033677) (lf 6936723451720333836310) (lf 114912724033677) (lf 114912724033677)) (lf 2023651) (lf 1035953265466703924)) (node (node (lf 1532075) (lf 1044959922079203408) (lf 1532075) (lf 1532075)) (node (lf 48933972254741) (lf 990895283120865316) (lf 48933972254741) (lf 48933972254741)) (lf 3260681) (lf 1135039059975962736))) (node (node (node (lf 1253511) (lf 138553498501216) (lf 1253511) (lf 1253511)) (node (lf 9076626847213796245654) (lf 7674521152677973508110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709622460577) (lf 8926462004)) (node (node (lf 1237015) (lf 1022435872199081998) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 7010510426915794632724) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1663147) (lf 1008900880973856812)) (node (node (lf 2617548835) (lf 1022431475763118118) (lf 2617548835) (lf 2617548835)) (node (lf 52232104501263) (lf 8560145016600784257046) (lf 52232104501263) (lf 52232104501263)) (lf 16980549861) (lf 8486421108292781178934)) (node (node (lf 130304812884109) (lf 6936642381429482881036) (lf 130304812884109) (lf 130304812884109)) (node (lf 135804653068439) (lf 7010609525898806263864) (lf 135804653068439) (lf 135804653068439)) (lf 3244337) (lf 8486529206778466173004))) (node (node (node (lf 13624254603) (lf 9372026976508780085344) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 990888684574605326) (lf 1548349) (lf 1548349)) (lf 107598678076771388835266596) (lf 1135019265209892940)) (node (node (lf 5972893717) (lf 124809334915092) (lf 5972893717) (lf 5972893717)) (node (lf 5436416071) (lf 7969840197942238478356) (lf 5436416071) (lf 5436416071)) (lf 16980484269) (lf 8855446056262632734764)) (node (node (lf 10846928731713944436742) (lf 124809335210040) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8781650092566125297806) (lf 6936804522011184791584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2072827) (lf 9371981917422762115126)) (node (node (lf 16040583311) (lf 6789122472035066576908) (lf 16040583311) (lf 16040583311)) (node (lf 1008925627905540248) (lf 7969885255928744820796) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227975) (lf 139651802185806)))) (node (node (node (node (lf 1597575) (lf 1035953265466703956) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 7969840193544191967244) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862871) (lf 8191327260602071187536) (lf 140202833862871) (lf 140202833862871)) (lf 3424615)) (node (node (lf 5435957263) (lf 1022398488668962828) (lf 5435957263) (lf 5435957263)) (node (lf 12819341497) (lf 8191327224318187470862) (lf 12819341497) (lf 12819341497)) (lf 57731273498665) (lf 1080981567373705302)) (node (node (lf 2214764557) (lf 1022420480244023328) (lf 2214764557) (lf 2214764557)) (node (lf 13893214411) (lf 6493974572352735019030) (lf 13893214411) (lf 13893214411)) (lf 1085498367919587536) (lf 8053751860)) (node (node (lf 12416524455) (lf 1022435875822960708) (lf 12416524455) (lf 12416524455)) (node (lf 123709085556881) (lf 8560289137286418513952) (lf 123709085556881) (lf 123709085556881)) (lf 8523849825) (lf 15436562534))) (node (node (node (lf 188423) (lf 8412724221582542372950) (lf 188423) (lf 188423)) (node (lf 31339772698647) (lf 1044956069225103372) (lf 31339772698647) (lf 31339772698647)) (lf 53332287299617) (lf 11543814188)) (node (node (lf 14027202705) (lf 1044959917515800588) (lf 14027202705) (lf 14027202705)) (node (lf 13356277955) (lf 7010483405318030360596) (lf 13356277955) (lf 13356277955)) (lf 614443) (lf 1135039056553410672)) (node (node (lf 778255) (lf 1022421580024102948) (lf 778255) (lf 778255)) (node (lf 121509793800333) (lf 8560081966206000955414) (lf 121509793800333) (lf 121509793800333)) (lf 2056403) (lf 126451891093556)) (node (node (lf 33538393350181) (lf 124809469722718) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775720983) (lf 8560081975002093977638) (lf 52232775720983) (lf 52232775720983)) (lf 3211543) (lf 1144052856300486780))) (node (node (node (lf 1253509) (lf 16107110512) (lf 1253509) (lf 1253509)) (node (lf 11511025036863824265240) (lf 6493974567954688507918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1013431976714698912) (lf 112162669371468)) (node (node (lf 118209782145171) (lf 1044959917650018318) (lf 118209782145171) (lf 118209782145171)) (node (lf 98530627489893313900199942) (lf 990888684977258516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693645) (lf 918836590108311596)) (node (node (lf 12013854883) (lf 1022418282294476848) (lf 12013854883) (lf 12013854883)) (node (lf 131405666967751) (lf 8191291199919214952470) (lf 131405666967751) (lf 131405666967751)) (lf 7986667575) (lf 123157516910646)) (node (node (lf 8707709976289488486540) (lf 7674512144379207122956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9076770979996205891734) (lf 990895284463042616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473717) (lf 1035940072535146572))) (node (node (node (lf 5167521805) (lf 9371981942711529554020) (lf 5167521805) (lf 5167521805)) (node (lf 8389107757) (lf 7010609502809062080526) (lf 8389107757) (lf 8389107757)) (lf 9003074085041039229124) (lf 1008919575289135182)) (node (node (lf 10268893333) (lf 1022405086409916438) (lf 10268893333) (lf 10268893333)) (node (lf 5973286981) (lf 7674701299961603538964) (lf 5973286981) (lf 5973286981)) (lf 16175194343) (lf 1144008871808794668)) (node (node (lf 12282306727) (lf 1022424880169648188) (lf 12282306727) (lf 12282306727)) (node (lf 62127843434573) (lf 8191201133424225517600) (lf 62127843434573) (lf 62127843434573)) (lf 14020088513050675347516) (lf 1144014369366933558)) (node (node (lf 1071961176731369614) (lf 7969714092754625363980) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123159866572952) (lf 990906279847919676) (lf 123159866572952) (lf 123159866572952)) (lf 3490125) (lf 1035941172046774350)))) (node (node (node (node (lf 1335443) (lf 126451891093588) (lf 1335443) (lf 1335443)) (node (lf 12550824099) (lf 7674701295563557027852) (lf 12550824099) (lf 12550824099)) (node (lf 139653010940118) (lf 999920078051590232) (lf 139653010940118) (lf 139653010940118)) (lf 3359091)) (node (node (lf 3288604689) (lf 1022408384273760268) (lf 3288604689) (lf 3288604689)) (node (lf 12819308705) (lf 5903633724897170210836) (lf 12819308705) (lf 12819308705)) (lf 128108608659657) (lf 16107217008)) (node (node (lf 270359) (lf 1022425977802244128) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 7305631311597431685142) (lf 1679437) (lf 1679437)) (lf 1085498367650955440) (lf 16107044916)) (node (node (lf 15637749925) (lf 1022431477910601798) (lf 15637749925) (lf 15637749925)) (node (lf 8265082710607389065360) (lf 7010591500505180471332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8389599345) (lf 17047175294))) (node (node (node (lf 1237127) (lf 8486529212276024311894) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 990873291411587086) (lf 105015777091735) (lf 105015777091735)) (lf 123710025212113) (lf 1135001673023848492)) (node (node (lf 12013723795) (lf 1022407284896333838) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 8191075026037589147668) (lf 55531042086981) (lf 55531042086981)) (lf 1941707) (lf 1144046255808168048)) (node (node (lf 6375858199) (lf 124809335046180) (lf 6375858199) (lf 6375858199)) (node (lf 8707800064226900869260) (lf 7305757412386998288406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9224480056518695862450) (lf 138546787582004)) (node (node (lf 97318390292621) (lf 5903597691702104670220) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110882003) (lf 8560118009296671146032) (lf 122610110882003) (lf 122610110882003)) (lf 3195173) (lf 1008918473160163404))) (node (node (node (lf 1384593) (lf 17046683768) (lf 1384593) (lf 1384593)) (node (lf 12416639145) (lf 7969714093854136991758) (lf 12416639145) (lf 12416639145)) (lf 1876195) (lf 125356808904804)) (node (node (lf 963870385950048390) (lf 1022413882368851988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151171) (lf 7231952420594004721684) (lf 118211393151171) (lf 118211393151171)) (lf 16175177957) (lf 1135009372222488620)) (node (node (lf 88255274378863047984037892) (lf 124809335144496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967695) (lf 999920073622405142) (lf 131405666967695) (lf 131405666967695)) (lf 16577781975) (lf 139650191573046)) (node (node (lf 12819243175) (lf 8559955859918876213260) (lf 12819243175) (lf 12819243175)) (node (lf 66526426882133) (lf 8191210153817619808312) (lf 66526426882133) (lf 66526426882133)) (lf 3277113) (lf 8265105228598277226574))) (node (node (node (lf 918813498284261508) (lf 1144039658134372452) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16980091053) (lf 990895281644470286) (lf 16980091053) (lf 16980091053)) (lf 57731273252903) (lf 123154228576340)) (node (node (lf 10805780629) (lf 1022418280549646358) (lf 10805780629) (lf 10805780629)) (node (lf 7047159881) (lf 8560145015501272629268) (lf 7047159881) (lf 7047159881)) (lf 17114718439) (lf 100063611633716)) (node (node (lf 2751782949) (lf 138003474776124) (lf 2751782949) (lf 2751782949)) (node (lf 101553901283135817486237712) (lf 8560145022098342395936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1139548161054703804) (lf 112162669264972)) (node (node (lf 11216124826914660876304) (lf 6936714439023520940044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 138553499295948) (lf 8560262131081817030716) (lf 138553499295948) (lf 138553499295948)) (lf 3375445) (lf 1144027563506466894)))) (node (node (node (node (lf 172037) (lf 138546787582036) (lf 172037) (lf 172037)) (node (lf 33538930286613) (lf 8560145011103226118156) (lf 33538930286613) (lf 33538930286613)) (lf 1843297) (lf 3219847)) (node (node (lf 10805715087) (lf 1022421578413490188) (lf 10805715087) (lf 10805715087)) (node (lf 12685025441) (lf 6936651393026784149524) (lf 12685025441) (lf 12685025441)) (lf 132506789388457) (lf 1144037459715145824)) (node (node (lf 2214780943) (lf 138003474546720) (lf 2214780943) (lf 2214780943)) (node (lf 12249124496039062568972) (lf 8191075027137100775446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056437) (lf 1035951066443415604)) (node (node (lf 1417387) (lf 1044959921408114758) (lf 1417387) (lf 1417387)) (node (lf 8855446076609772716176) (lf 8560118002699601379364) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3449251) (lf 1080989267377651812))) (node (node (node (lf 335889) (lf 1035945570093285462) (lf 335889) (lf 335889)) (node (lf 105015642841255) (lf 6936651389728249266190) (lf 105015642841255) (lf 105015642841255)) (lf 123710025113761) (lf 112159112134708)) (node (node (lf 5704687637) (lf 1022421578547707918) (lf 5704687637) (lf 5704687637)) (node (lf 125907840344261) (lf 7674584206371291693076) (lf 125907840344261) (lf 125907840344261)) (lf 1958091) (lf 139647037456504)) (node (node (lf 6509830161) (lf 1022418281623388198) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 7674701301061115166742) (lf 1695823) (lf 1695823)) (lf 8389566517) (lf 12483739702)) (node (node (lf 97318390243469) (lf 8190993956846249820172) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441649815) (lf 990906279042613296) (lf 119311441649815) (lf 119311441649815)) (lf 3260711) (lf 117661435084876))) (node (node (node (lf 1646761) (lf 1026943868396666976) (lf 1646761) (lf 1646761)) (node (lf 1126004373065261234) (lf 6789140487533087719438) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1876069) (lf 963882479503720524)) (node (node (lf 3825410071) (lf 1022424877485293588) (lf 3825410071) (lf 3825410071)) (node (lf 8486466154191170060422) (lf 8191183112428646236180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484325) (lf 8265105209906579554348)) (node (node (lf 1026913085091496068) (lf 1022421581366280248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131406606491791) (lf 7674638256163890004000) (lf 131406606491791) (lf 131406606491791)) (lf 8121032761) (lf 8486529194683838267446)) (node (node (lf 12819194023) (lf 7969669056758351577100) (lf 12819194023) (lf 12819194023)) (node (lf 103972048137830297584074776) (lf 8191327247407931654200) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293509) (lf 9298122896727891165262))) (node (node (node (lf 9731956875) (lf 9372026979807314968678) (lf 9731956875) (lf 9731956875)) (node (lf 12819325111) (lf 7969849201842958352398) (lf 12819325111) (lf 12819325111)) (lf 128108608413863) (lf 9060679764)) (node (node (lf 14563942553) (lf 1022435872735952918) (lf 14563942553) (lf 14563942553)) (node (lf 15638012103) (lf 7969930269934786052116) (lf 15638012103) (lf 15638012103)) (lf 2089199) (lf 1523764)) (node (node (lf 3288670245) (lf 1022431477373730878) (lf 3288670245) (lf 3288670245)) (node (lf 132505178595533) (lf 8191246169420499304480) (lf 132505178595533) (lf 132505178595533)) (lf 140203773386943) (lf 123157785346132)) (node (node (lf 1450129) (lf 7674638245168773726220) (lf 1450129) (lf 1450129)) (node (lf 6510338135) (lf 8560262132181328658494) (lf 6510338135) (lf 6510338135)) (lf 3178841) (lf 117655797940308))))) (node (node (node (node (node (lf 1204357) (lf 1026943867054456916) (lf 1204357) (lf 1204357)) (node (lf 16174686377) (lf 990893082486964236) (lf 16174686377) (lf 16174686377)) (node (lf 8523604055) (lf 8191327255104513048646) (lf 8523604055) (lf 8523604055)) (lf 3457381)) (node (node (lf 1140973581) (lf 9372081028500401651824) (lf 1140973581) (lf 1140973581)) (node (lf 2089151) (lf 990906276760911886) (lf 2089151) (lf 2089151)) (lf 62129454243941) (lf 1008923973335646294)) (node (node (lf 172045) (lf 1022408385615937568) (lf 172045) (lf 172045)) (node (lf 15638077641) (lf 8560262109091584475156) (lf 15638077641) (lf 15638077641)) (lf 62129454063665) (lf 139650460008500)) (node (node (lf 7046897705) (lf 1044959920871243838) (lf 7046897705) (lf 7046897705)) (node (lf 132505178595473) (lf 990910676015448096) (lf 132505178595473) (lf 132505178595473)) (lf 9408965512754617893054) (lf 117660227403862))) (node (node (node (lf 1351813) (lf 14362280022) (lf 1351813) (lf 1351813)) (node (lf 1499191) (lf 990910674673270796) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 94566925893676)) (node (node (lf 14026940557) (lf 124809334849548) (lf 14026940557) (lf 14026940557)) (node (lf 104465954111648) (lf 6493974571253223391252) (lf 104465954111648) (lf 104465954111648)) (lf 1080992019110232232) (lf 125353252028516)) (node (node (lf 516119) (lf 1022413883442593828) (lf 516119) (lf 516119)) (node (lf 130306960662733) (lf 7010555464011580047382) (lf 130306960662733) (lf 130306960662733)) (lf 2023635) (lf 1080989262411497524)) (node (node (lf 1400971) (lf 124809335472216) (lf 1400971) (lf 1400971)) (node (lf 12544308436063486623764) (lf 8191201135623248773156) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293449) (lf 1144046259230720112))) (node (node (node (lf 1384583) (lf 139653010145376) (lf 1384583) (lf 1384583)) (node (lf 9076653869361651826838) (lf 7969669057857863204878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1013431976714764496) (lf 139646903238708)) (node (node (lf 5838921751) (lf 124809334865934) (lf 5838921751) (lf 5838921751)) (node (lf 1026932878649892996) (lf 990883187419037716) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9224444023323630321834) (lf 1080958476085526572)) (node (node (lf 11208532131) (lf 1022435873809694758) (lf 11208532131) (lf 11208532131)) (node (lf 100949364644900102929465414) (lf 990900779739562006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16913440996) (lf 1026920777310175286)) (node (node (lf 6936768500368374268044) (lf 7010429357724455305228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002144061571270) (lf 7231970454783723536440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260721) (lf 8855464088253328293964))) (node (node (node (lf 11476787339) (lf 9372081019704308629600) (lf 11476787339) (lf 11476787339)) (node (lf 4094074925) (lf 8191147080333092323342) (lf 4094074925) (lf 4094074925)) (lf 130307766132933) (lf 1144026464598868044)) (node (node (lf 3825475609) (lf 138003474448404) (lf 3825475609) (lf 3825475609)) (node (lf 5973286983) (lf 990895282047123476) (lf 5973286983) (lf 5973286983)) (lf 15906480301) (lf 9298239971626505338924)) (node (node (lf 10847144904496058220550) (lf 1022439173552586808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125265038) (lf 990893083829141536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089211) (lf 1080963974181027894)) (node (node (lf 855780697633505422) (lf 6936696424625011425292) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123159866687640) (lf 990900782289698876) (lf 123159866687640) (lf 123159866687640)) (lf 3293511) (lf 8486529207877977800782)))) (node (node (node (node (lf 1204363) (lf 1080989262411497556) (lf 1204363) (lf 1204363)) (node (lf 12550856883) (lf 990895281510252556) (lf 12550856883) (lf 12550856883)) (node (lf 140202833862863) (lf 999920077514719312) (lf 140202833862863) (lf 140202833862863)) (lf 3309929)) (node (node (lf 2214731789) (lf 1022399588180606988) (lf 2214731789) (lf 2214731789)) (node (lf 12819341489) (lf 999920073085534222) (lf 12819341489) (lf 12819341489)) (lf 66528037642343) (lf 117655797940229)) (node (node (lf 4093911061) (lf 1022421579755667488) (lf 4093911061) (lf 4093911061)) (node (lf 13758980291) (lf 6936696430122569564182) (lf 13758980291) (lf 13758980291)) (lf 1085498367919587504) (lf 138546787287092)) (node (node (lf 15637749927) (lf 124809335308356) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353737) (lf 6789149506826970382372) (lf 132506252353737) (lf 132506252353737)) (lf 8523817073) (lf 16107651184))) (node (node (node (lf 319495) (lf 8486511197877514797142) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 5534689832924518449166) (lf 34638307581975) (lf 34638307581975)) (lf 6510288929) (lf 1026915281966759980)) (node (node (lf 10134659219) (lf 1022398488803180558) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 7674566191972782178324) (lf 14161600707) (lf 14161600707)) (lf 1958125) (lf 1144046255204073477)) (node (node (lf 778303) (lf 1022424878559035428) (lf 778303) (lf 778303)) (node (lf 130306960629901) (lf 6936804516513626652694) (lf 130306960629901) (lf 130306960629901)) (lf 1859795) (lf 131949449314356)) (node (node (lf 26941055082509) (lf 138003609256030) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 6936804525309719674918) (lf 48934106488855) (lf 48934106488855)) (lf 3277079) (lf 8855365009061525962828))) (node (node (node (lf 1384581) (lf 138554572243056) (lf 1384581) (lf 1384581)) (node (lf 94300641405253634983526424) (lf 7010483402019495477262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1013430876934635680) (lf 12483338324)) (node (node (lf 819738705199775878) (lf 1022399588717477908) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 98531217785703672605851654) (lf 8560081965106489327636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315693613) (lf 12483657772)) (node (node (lf 8338730055520019054755) (lf 1022420481317765168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912858267791) (lf 8560226081394077073430) (lf 114912858267791) (lf 114912858267791)) (lf 17114783975) (lf 131953610063926)) (node (node (lf 8707709974640019669132) (lf 7969660049559096819724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061472918) (lf 8191201146618365050936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506485) (lf 1080976068808933452))) (node (node (node (lf 5167751181) (lf 9298240002412830916708) (lf 5167751181) (lf 5167751181)) (node (lf 12685107373) (lf 7305757407988951777294) (lf 12685107373) (lf 12685107373)) (lf 9003074085041039229092) (lf 1144027564110495822)) (node (node (lf 10805780631) (lf 1022407285433204758) (lf 10805780631) (lf 10805780631)) (node (lf 7047028805) (lf 7969849205141493235732) (lf 7047028805) (lf 7047028805)) (lf 17114734831) (lf 9372080991117006307372)) (node (node (lf 15503646887) (lf 1022431477239513148) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192783) (lf 8560136014899087638560) (lf 62128917192783) (lf 62128917192783)) (lf 139104664395965) (lf 9372080996614564446262)) (node (node (lf 1071961176731336846) (lf 990879888347234316) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 139103322218701) (lf 8191291220809935880252) (lf 139103322218701) (lf 139103322218701)) (lf 3440975) (lf 9298239990318203011150)))) (node (node (node (node (lf 1597587) (lf 131949449314388) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 7969849200743446724620) (lf 12550824083) (lf 12550824083)) (node (lf 139653010940110) (lf 1044956074325377112) (lf 139653010940110) (lf 139653010940110)) (lf 3252619)) (node (node (lf 5436088337) (lf 1022413881831981068) (lf 5436088337) (lf 5436088337)) (node (lf 12819243169) (lf 6051207677487115059220) (lf 12819243169) (lf 12819243169)) (lf 132506789404873) (lf 1089656)) (node (node (lf 270351) (lf 1022431475360464928) (lf 270351) (lf 270351)) (node (lf 44535388872717) (lf 7674566193072293806102) (lf 44535388872717) (lf 44535388872717)) (lf 1085497268139327664) (lf 983092)) (node (node (lf 12416589993) (lf 1022435875957178438) (lf 12416589993) (lf 12416589993)) (node (lf 8855378520966094717072) (lf 7231952429390097743908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389599329) (lf 1080987068354396256))) (node (node (node (lf 1368199) (lf 8855464093750886432854) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 8191020979543525720078) (lf 101717107859607) (lf 101717107859607)) (lf 123710025212065) (lf 1144008872278605868)) (node (node (lf 14161207443) (lf 1022408384407977998) (lf 14161207443) (lf 14161207443)) (node (lf 97926090784102505085681668) (lf 8560009907512451268628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941675) (lf 138547391594616)) (node (node (lf 6375858191) (lf 1022439172210409508) (lf 6375858191) (lf 6375858191)) (node (lf 8707854109071898132620) (lf 7969840199041750106134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131093) (lf 139646433427508)) (node (node (lf 95119232770189) (lf 6493893502061884063756) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 8191201142220318539824) (lf 122610110881991) (lf 122610110881991)) (lf 3309861) (lf 1026932871938080844))) (node (node (node (lf 1646737) (lf 139654889193596) (lf 1646737) (lf 1646737)) (node (lf 12416639129) (lf 990879888481452046) (lf 12416639129) (lf 12416639129)) (lf 1892579) (lf 131953878671472)) (node (node (lf 1253401) (lf 1022418280415428628) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 7674674278363839266836) (lf 127008023109831) (lf 127008023109831)) (lf 16980517101) (lf 1144016571477245996)) (node (node (lf 88255274414891845003001860) (lf 1022439173015715888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122609439694991) (lf 8560289131788860375062) (lf 122609439694991) (lf 122609439694991)) (lf 16577781943) (lf 8855446061760190873654)) (node (node (lf 11879637135) (lf 5903633720499123699724) (lf 11879637135) (lf 11879637135)) (node (lf 66526963769431) (lf 8560145035292481929272) (lf 66526963769431) (lf 66526963769431)) (lf 3350935) (lf 8412679181188222074958))) (node (node (node (lf 918828891447050372) (lf 9372081021903331885156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138551150198956) (lf 8191201123528620867598) (lf 138551150198956) (lf 138551150198956)) (lf 108203214782563847118798918) (lf 131950321729620)) (node (node (lf 12416393365) (lf 1022424877619511318) (lf 12416393365) (lf 12416393365)) (node (lf 13490512069) (lf 990899680093700116) (lf 13490512069) (lf 13490512069)) (lf 16040911055) (lf 1144014369366392884)) (node (node (lf 3288670247) (lf 1022439173821022268) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461298454544) (lf 990899680899006496) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1139548161054572732) (lf 963883582437900366)) (node (node (lf 1450157) (lf 990882087370522636) (lf 1450157) (lf 1450157)) (node (lf 16913244364) (lf 8560289152679581302844) (lf 16913244364) (lf 16913244364)) (lf 3424597) (lf 9372081009808703979598)))) (node (node (node (node (lf 303109) (lf 139646433427540) (lf 303109) (lf 303109)) (node (lf 31339638464533) (lf 990899679556829196) (lf 31339638464533) (lf 31339638464533)) (lf 53332690018385) (lf 3375485)) (node (node (lf 11879456911) (lf 1022424876948422668) (lf 11879456911) (lf 11879456911)) (node (lf 12416589985) (lf 7010438369321756573716) (lf 12416589985) (lf 12416589985)) (lf 1080992019110461640) (lf 1035953267547095140)) (node (node (lf 6375612439) (lf 1022439171941974048) (lf 6375612439) (lf 6375612439)) (node (lf 114912724082829) (lf 8560009908611962896406) (lf 114912724082829) (lf 114912724082829)) (lf 2007267) (lf 1080987063388209204)) (node (node (lf 11611234467) (lf 1022435876628267088) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 7010609514903689986084) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 125356808798308))) (node (node (node (lf 598033) (lf 1080981566367072342) (lf 598033) (lf 598033)) (node (lf 7010591510958326464662) (lf 7010438366023221690382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709890961617) (lf 1089588)) (node (node (lf 83572884127876) (lf 1022424877082640398) (lf 83572884127876) (lf 83572884127876)) (node (lf 918844288368394372) (lf 990882087907393556) (lf 918844288368394372) (lf 918844288368394372)) (lf 1958059) (lf 1144052852743716988)) (node (node (lf 15100813465) (lf 1022421580158320678) (lf 15100813465) (lf 15100813465)) (node (lf 52232238784583) (lf 7969849206241004863510) (lf 52232238784583) (lf 52232238784583)) (lf 7852564565) (lf 1008908583326974006)) (node (node (lf 103915728511117) (lf 5903624713299868942348) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804250415255) (lf 8191291214212866113584) (lf 135804250415255) (lf 135804250415255)) (lf 3309863) (lf 8486466156383682871372))) (node (node (node (lf 7379454317793767374980) (lf 8855473106447699329120) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1126004373065261226) (lf 6936723447322287325198) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 57731139018789) (lf 1026932874152804428)) (node (node (lf 5972893719) (lf 1022425976996937748) (lf 5972893719) (lf 5972893719)) (node (lf 8486466157489704943750) (lf 8560117993903508357140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676941) (lf 125355869110316)) (node (node (lf 1026915284114751620) (lf 1022424879901212728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 990888685782564896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8120901689) (lf 1026920778652483638)) (node (node (lf 11476983951) (lf 990874390789013516) (lf 11476983951) (lf 11476983951)) (node (lf 123709622509769) (lf 8560289150480558047288) (lf 123709622509769) (lf 123709622509769)) (lf 3342661) (lf 123159127523406))) (node (node (node (lf 13892722831) (lf 1135033558257041510) (lf 13892722831) (lf 13892722831)) (node (lf 1564859) (lf 990896381156114446) (lf 1564859) (lf 1564859)) (lf 9076870068535266394310) (lf 139646903238740)) (node (node (lf 14564139161) (lf 124809334931478) (lf 14564139161) (lf 14564139161)) (node (lf 14027399365) (lf 990906277163565076) (lf 14027399365) (lf 14027399365)) (lf 1958095) (lf 123157785346100)) (node (node (lf 3825541157) (lf 1022435875420307518) (lf 3825541157) (lf 3825541157)) (node (lf 123709085573321) (lf 7969930276531855818784) (lf 123709085573321) (lf 123709085573321)) (lf 1148555360443678942) (lf 131953878499412)) (node (node (lf 1974449) (lf 990888684440387596) (lf 1974449) (lf 1974449)) (node (lf 6510338127) (lf 999920076306759742) (lf 6510338127) (lf 6510338127)) (lf 3277145) (lf 15033172052))))) (node (node (node (node (node (lf 1138823) (lf 1080987063388209236) (lf 1138823) (lf 1138823)) (node (lf 16174686353) (lf 7010609501709550452748) (lf 16174686353) (lf 16174686353)) (node (lf 8523604047) (lf 999920076843630662) (lf 8523604047) (lf 8523604047)) (lf 3506533)) (node (node (lf 2214731791) (lf 1144052852273938552) (lf 2214731791) (lf 2214731791)) (node (lf 17114325179) (lf 8191291195521168441358) (lf 17114325179) (lf 17114325179)) (lf 66527500755045) (lf 1026938371845161046)) (node (node (lf 499733) (lf 1022413883174158368) (lf 499733) (lf 499733)) (node (lf 15638143177) (lf 999920073488187412) (lf 15638143177) (lf 15638143177)) (lf 7583965233) (lf 123151745450036)) (node (node (lf 11342766245) (lf 1022425980218163268) (lf 11342766245) (lf 11342766245)) (node (lf 123709085556937) (lf 8191327234213792120864) (lf 123709085556937) (lf 123709085556937)) (lf 8523849849) (lf 15033909344))) (node (node (node (lf 1613957) (lf 138552827412566) (lf 1613957) (lf 1613957)) (node (lf 34638441930791) (lf 8560262104693537964044) (lf 34638441930791) (lf 34638441930791)) (lf 6510338081) (lf 819749699107340332)) (node (node (lf 11879587985) (lf 138003474382860) (lf 11879587985) (lf 11879587985)) (node (lf 103366442483872) (lf 6789122476433113088020) (lf 103366442483872) (lf 103366442483872)) (lf 1080992018976014504) (lf 1080990363466727526)) (node (node (lf 778263) (lf 1022418281489170468) (lf 778263) (lf 778263)) (node (lf 121510062301325) (lf 7674638250666331865110) (lf 121510062301325) (lf 121510062301325)) (lf 2023603) (lf 125352379449396)) (node (node (lf 12550758563) (lf 1022439175700070488) (lf 12550758563) (lf 12550758563)) (node (lf 1761367) (lf 8560136017098110894116) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 138550948364408))) (node (node (node (lf 1646727) (lf 15301804132) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 990874390923231246) (lf 1515577) (lf 1515577)) (lf 8302034753247350751392) (lf 1026920779524898870)) (node (node (lf 10256777044238889312262) (lf 138003474399246) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1630279) (lf 6936768486617095995412) (lf 1630279) (lf 1630279)) (lf 7584194605) (lf 1144008871808237612)) (node (node (lf 11476967587) (lf 124809335062566) (lf 11476967587) (lf 11476967587)) (node (lf 114912858300559) (lf 8191246163922941165590) (lf 114912858300559) (lf 114912858300559)) (lf 8121147479) (lf 1035927976699134006)) (node (node (lf 8707709976289488486564) (lf 7231790286609372577804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191327264458147414166) (lf 7674692312553558081592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309873) (lf 1026932873280389196))) (node (node (node (lf 13624270987) (lf 1035953266674679908) (lf 13624270987) (lf 13624270987)) (node (lf 68723570810925) (lf 6936804512115580141582) (lf 68723570810925) (lf 68723570810925)) (lf 134705812644005) (lf 963883579015348302)) (node (node (lf 5972959257) (lf 1022439171136667668) (lf 5972959257) (lf 5972959257)) (node (lf 7047028807) (lf 8191201126827155750932) (lf 7047028807) (lf 7047028807)) (lf 9298240007367613317292) (lf 9372026947921477763116)) (node (node (lf 88859811120682653817520134) (lf 1044959920468590648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 7674692299359418548256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056379) (lf 9372026953419035902006)) (node (node (lf 1071961176731369638) (lf 7010483400919983849484) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311374549144) (lf 8191246184813662093372) (lf 119311374549144) (lf 119311374549144)) (lf 3342663) (lf 8855464089352839921742)))) (node (node (node (node (lf 1335435) (lf 125352379449428) (lf 1335435) (lf 1335435)) (node (lf 12282388643) (lf 8191201122429109239820) (lf 12282388643) (lf 12282388643)) (node (lf 140202699579599) (lf 1044956073788506192) (lf 140202699579599) (lf 140202699579599)) (lf 3285391)) (node (node (lf 3288473613) (lf 1022405085738827788) (lf 3288473613) (lf 3288473613)) (node (lf 12819341473) (lf 1044956069359321102) (lf 12819341473) (lf 12819341473)) (lf 66528037642341) (lf 1144031962157006934)) (node (node (lf 4093911053) (lf 1130507970812559392) (lf 4093911053) (lf 4093911053)) (node (lf 13893198019) (lf 7010483406417541988374) (lf 13893198019) (lf 13893198019)) (lf 8892402629997261095088) (lf 1008923970718318644)) (node (node (lf 11879653541) (lf 1022439174357893188) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353681) (lf 6789194542823244169252) (lf 132506252353681) (lf 132506252353681)) (lf 8523817057) (lf 1523832))) (node (node (node (lf 581639) (lf 8855446079352376918102) (lf 581639) (lf 581639)) (node (lf 101717107957911) (lf 5903624714399380570126) (lf 101717107957911) (lf 101717107957911)) (lf 6510223393) (lf 94566926450732)) (node (node (lf 12013707411) (lf 1022399588314824718) (lf 12013707411) (lf 12013707411)) (node (lf 8338874188302428700867) (lf 7969714097152671875092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941731) (lf 1144046255673950320)) (node (node (lf 4228046863) (lf 1022425978070679588) (lf 4228046863) (lf 4228046863)) (node (lf 8707854109071898132676) (lf 990893083158052886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859763) (lf 1135039055815114804)) (node (node (lf 33538124849165) (lf 127558584336488) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232641372183) (lf 8560118003799113007142) (lf 52232641372183) (lf 52232641372183)) (lf 3293463) (lf 927853681478058060))) (node (node (node (lf 1646725) (lf 139654083887216) (lf 1646725) (lf 1646725)) (node (lf 11511308765289750265880) (lf 7231844330904412749838) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 827491) (lf 1523845)) (node (node (lf 963853893275631750) (lf 1022405086275698708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217821732469624815622) (lf 6936804515414115024916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389500973) (lf 1080966176693944364)) (node (node (lf 55528894341157) (lf 1022424879364341808) (lf 55528894341157) (lf 55528894341157)) (node (lf 131406606508239) (lf 990910675344359446) (lf 131406606508239) (lf 131406606508239)) (lf 17114783959) (lf 12214796342)) (node (node (lf 8707709976289488437388) (lf 990873291277369356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 8560136028093227171896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522869) (lf 1080977167783460942))) (node (node (node (lf 112711552835723) (lf 9372026978707803340900) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091067) (lf 7674692289463813898254) (lf 16980091067) (lf 16980091067)) (lf 9003074083391570215076) (lf 117656804573268)) (node (node (lf 12416393367) (lf 1022408384944848918) (lf 12416393367) (lf 12416393367)) (node (lf 5973352521) (lf 990896381558767636) (lf 5973352521) (lf 5973352521)) (lf 16175194319) (lf 102266795638836)) (node (node (lf 8486322021408760414342) (lf 1022435875286089788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192781) (lf 990896382364074016) (lf 62128917192781) (lf 62128917192781)) (lf 139104127525053) (lf 13691732044)) (node (node (lf 1071961176328683662) (lf 8191075021639542636556) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 15034196172) (lf 990910677894496316) (lf 15034196172) (lf 15034196172)) (lf 3244369) (lf 9372026966613175435342)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135039055815114836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 990896381021896716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1144037465621446862) (lf 8560289168072744091736) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3449251)) (node (node (lf 5436219409) (lf 1022418279878557708) (lf 5436219409) (lf 5436219409)) (node (lf 12685090993) (lf 6124994653782087483412) (lf 12685090993) (lf 12685090993)) (lf 132506789404841) (lf 16912523388)) (node (node (lf 516129) (lf 1022435873407041568) (lf 516129) (lf 516129)) (node (lf 12249124497688531386436) (lf 7969714098252183502870) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 111830139851395718072385586) (lf 16912449588)) (node (node (lf 15637815465) (lf 124809335324742) (lf 15637815465) (lf 15637815465)) (node (lf 8855446076609906966672) (lf 7674674287159932289060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8389533793) (lf 1135030263882940512))) (node (node (node (lf 1630343) (lf 1026938370838528086) (lf 1630343) (lf 1630343)) (node (lf 135802102669479) (lf 5903633721598635327502) (lf 135802102669479) (lf 135802102669479)) (lf 123710025179345) (lf 100064484048948)) (node (node (lf 945853788350218387) (lf 1022413881966198798) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 97926681079912863791333380) (lf 6936714443421567451156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958115) (lf 138547525812344)) (node (node (lf 1318945) (lf 1044959919126413348) (lf 1318945) (lf 1318945)) (node (lf 8707854107422429315212) (lf 990895282181341206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566565) (lf 1144052852273938484)) (node (node (lf 103915460059277) (lf 6936615359831718608908) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804653084887) (lf 8191210149419573297200) (lf 135804653084887) (lf 135804653084887)) (lf 3162407) (lf 1035940071327039564))) (node (node (node (lf 1384601) (lf 8486529217773582450784) (lf 1384601) (lf 1384601)) (node (lf 101717040758936) (lf 8191075022739054264334) (lf 101717040758936) (lf 101717040758936)) (lf 1859779) (lf 12483338360)) (node (node (lf 1677910037) (lf 1022420479438716948) (lf 1677910037) (lf 1677910037)) (node (lf 7896134315035445444742) (lf 7969822183543728963604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175177933) (lf 7896134299634698403884)) (node (node (lf 774711505958748292) (lf 1044959919931719728) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131406606491847) (lf 990882088712699936) (lf 131406606491847) (lf 131406606491847)) (lf 16577650871) (lf 9298167919530025418806)) (node (node (lf 12819243151) (lf 6789077436038792790028) (lf 12819243151) (lf 12819243151)) (node (lf 66526963769429) (lf 990900782021263416) (lf 66526963769429) (lf 66526963769429)) (lf 3547567) (lf 8486466157483194499150))) (node (node (node (lf 918828891648401540) (lf 1080990362460094566) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564735) (lf 8560136005003482988558) (lf 1564735) (lf 1564735)) (lf 131407277777063) (lf 131950455947348)) (node (node (lf 14563877013) (lf 1022425977131155478) (lf 14563877013) (lf 14563877013)) (node (lf 14027399367) (lf 8560172037099036901396) (lf 14027399367) (lf 14027399367)) (lf 1958119) (lf 112162668904500)) (node (node (lf 3825541159) (lf 1044959920737026108) (lf 3825541159) (lf 3825541159)) (node (lf 101553901350691461164236816) (lf 7674737335355692335136) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1139548160517701820) (lf 13825949774)) (node (node (lf 16174686381) (lf 990883186882166796) (lf 16174686381) (lf 16174686381)) (node (lf 138553499295948) (lf 8191291221909447508030) (lf 138553499295948) (lf 138553499295948)) (lf 3490133) (lf 1026938369496236116)))) (node (node (node (node (lf 565253) (lf 1144052852273938516) (lf 565253) (lf 565253)) (node (lf 33538661720085) (lf 990900779068473356) (lf 33538661720085) (lf 33538661720085)) (lf 6510338137) (lf 3441021)) (node (node (lf 14026940559) (lf 1022425976460066828) (lf 14026940559) (lf 14026940559)) (node (lf 104466222612656) (lf 7969669061156398088212) (lf 104466222612656) (lf 104466222612656)) (lf 1080992019110461608) (lf 1035953267681312868)) (node (node (lf 4228128783) (lf 1130525562998865952) (lf 4228128783) (lf 4228128783)) (node (lf 121509793849485) (lf 6789140491931134230550) (lf 121509793849485) (lf 121509793849485)) (lf 2007251) (lf 1135030259721961524)) (node (node (lf 12550774955) (lf 124809335406672) (lf 12550774955) (lf 12550774955)) (node (lf 14430134467) (lf 7674692301558441803812) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 1144039662160953444))) (node (node (node (lf 79791760605869320014184452) (lf 131956428636256) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9076653869361651925158) (lf 7231799294908138962958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709890961569) (lf 125353251864628)) (node (node (lf 10000416900) (lf 1022425976594284558) (lf 10000416900) (lf 10000416900)) (node (lf 8412634141899923931268) (lf 8560027921910960783380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859787) (lf 1144052852877934716)) (node (node (lf 15100813457) (lf 1022424878693253158) (lf 15100813457) (lf 15100813457)) (node (lf 44535523106831) (lf 990896381692985366) (lf 44535523106831) (lf 44535523106831)) (lf 7852564533) (lf 102266796179510)) (node (node (lf 130304007577741) (lf 6493920523659648335884) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631447) (lf 1044956071641022512) (lf 122609976631447) (lf 122609976631447)) (lf 3440941) (lf 963882478497087564))) (node (node (node (lf 9597722763) (lf 1080987063925211232) (lf 9597722763) (lf 9597722763)) (node (lf 1126003273486450858) (lf 6936768483318561112078) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 107598678076773038304280644) (lf 1080976069815566412)) (node (node (lf 2214797333) (lf 1022431474555158548) (lf 2214797333) (lf 2214797333)) (node (lf 1646665) (lf 7010609506107596963860) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 11543707692)) (node (node (lf 1026915284316102788) (lf 1022431476971077688) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8191291231262545068174) (lf 8191147090228696973344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66527500640313) (lf 9371972910223507357750)) (node (node (lf 12819193999) (lf 8191029985643268849676) (lf 12819193999) (lf 12819193999)) (node (lf 123709622509721) (lf 8191210156016643063868) (lf 123709622509721) (lf 123709622509721)) (lf 3162439) (lf 13825409102))) (node (node (node (lf 13892706443) (lf 1144040757646000230) (lf 13892706443) (lf 13892706443)) (node (lf 17114325179) (lf 8191210130727875624974) (lf 17114325179) (lf 17114325179)) (lf 9076870068535266394278) (lf 139647037456468)) (node (node (lf 270357) (lf 1022439171270885398) (lf 270357) (lf 270357)) (node (lf 14564270277) (lf 8560226080294565445652) (lf 14564270277) (lf 14564270277)) (lf 1974385) (lf 125356808634420)) (node (node (lf 7046766629) (lf 138003474792510) (lf 7046766629) (lf 7046766629)) (node (lf 132505178595529) (lf 990906277968871456) (lf 132505178595529) (lf 132505178595529)) (lf 1148555360443678910) (lf 12483231828)) (node (node (lf 132503030833321) (lf 8560081960708442816524) (lf 132503030833321) (lf 132503030833321)) (node (lf 8523620447) (lf 1044956072580546622) (lf 8523620447) (lf 8523620447)) (lf 3318163) (lf 983124))))))
set_option maxRecDepth 524288 in
private def p19378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ac0f681a102dd305e07a80bc8b7b146429e459f8b3e16f40f84bdd8aba15645ee4bdb982e2f6a665c4cf0ad533260638cc78b521342662c54308d5330e270857099830de4185835c83f707ec0fc805c997f13ec62f4cbd850a32ee27d858299570fbc2b847658ece163c3b24c718a9e14f2622c4e10ae530de27c8c5e982f156c60b4623876a0fa230dc4f9081a15f230cc18f02bd185e0cb84a08c2b167c2de81f28c27026c02e460f814e0502306c19709490d7e25d835e8c030aac16d45ff805e32ea2fbc021188917d60128c368bc71594638445f89b232aa060c0210181113e227845e88eb114423a4153803a054a0aac01d02a9054600e8150856f007c15b42b5803e0ad215cc01f0571031e01580c682cb00b40b24167805a059a0b1c02d02c505a60168168859b00bc16642cf805e0b3a165c02f0595145e31185168b77183c2dd45c58c1e17122ebc6150bc5173e2eb85ce8be318042fb45eb8c0217aa2e4c6170b91177630b85f48bab17542ee45e78baa17c22ecc5d50bcd171e2ff860c8b7b17fc2e345b78bfe16f22dac5ff0b69169e30d85d88b4b18642db45178c26145a01fc5a7007d167e2d2803e8b3b167c01f44d18b3a00fa230c44f08c106c626881b0996f00c465b4cb589b232d2628c03318a1328e2b28ca2813b00c404e4b1186f62c42656c4d71959321e0cd8c8687cb15941f24c7d8ac631f2636c56518d9318e27d8c6298bf159462f4c478066311a038c0a300e1312e01b8c4a898f158c2634c35830e30d229ec5650a7905be01a816e85b700dc16d42dd806e0b7216cc03705b10b5e01b82d68b0315942c0457f8aca15fa2c1c5650b0515f62b2857c8b0b15942c2449f8aca127a0acc02502b109862b382608aeb158c2ba4075804201d2039c02100e5053622c814c855f115c15740bf804602fa18dc0230635033e01980ce81a700cc06940d180660342040c031010101de0108076817b008c05e40cd80660332236c45308d911fe22a847e88fb115423e4157804a055a0afc02502bd056e012815a82bb00940ae42bf804e0afa15ec02705790b0e01382c28583009c16042c5804e0b1212cc56704b1096e2b3825a84bb159c12e425f8ace097a237c45308dd15de2b185768ae7158c2b945718ac615c21a3c031068d07de26c81f69977025c171837480cf019c26242ad85b6115c156853293ab27540828a92983f14cc05b8c1e99730e7c1d08016983f130425f8069183d0d1e04f8347196f019c0404cb584060e12588c4ef06160d8a527ca4f02462c42659c2b315e932c651a8105137532be58c812314a92bd657a8105143932b6277837b0a210e1627783850a2132ae10081ce8ad715842b54aa5954a04144f04ca989de0e0428849e581fe04144f2461191b2226c085890c8c0b110c0a045cb8442181430885ca83ef008401281f703360722653c4bd0a2132960b98948994713b42bf4ca184f60902305c4f118b517b630586170bd9327e30886048b4318542d0803e86eb0dd42f7c5ef007d180e30186170c3d16a630c85a8993b0eb43334c9b8fba1004410438f871e017264cc031006a07a264bcc4903cd209e41384010fc1325607d80a700b9324e054805c9923142415345f38be60e922f7c5a10c2a17ba647c2970a19323604f805c991703f402e4c8983fa0a92103c207040a0172643c1f7190b13c40f54c5d8aca13ec62e4c838aca1534279857e98e331c42bf45f98c2e17e2640c1f503d531fe2b38c7e813b02740404c7f84b214842b94c7d89aa15ca63dc567041a09ec1304c7986f60d8263bc30b065d31d6180805c984f159c2ba85770a42309a2d1c5a3007d31ce26b850a879b159c27683cc98e3149c12c4c6f89e21442636c4ed0af930962b385770aea12d42908c2498d713c40f34c598ace068c62c4c6983461312633c05500b2050260ec5670ae6148460e4c6585aa30621f2c4ed0b050f861f0805907c9318e2b383cd84fe160a1e3c3cd0a4a0f1a630c311061e005a240c45509ea0b542a9848098bf153c2be4c5d850e15fa62dc1fd0a19316613e825c983f115c22c8016898f0fb460f4319898e0dac184806d0631315e26e84c498ab114c2a184db08d9314e10081c698a303c40664bc18a0e14045e04c4f89ee177a2d1c60f0b4531361088533016a0902625c2ab05b131260128187028a056a038c021037a01c2058c0b1015e14ca623c0cd0aae033a622c4f100ee01c426b8c4380c606942624c418046030260cc555183130fe2938531078930f621d851098770ecc1db853296ef0b941778b769873008c07a805c986f05140ab4c35828a0562619c2f505ee0cba618c4f5185f0c2c2624c2d85ee0d241cc4c2b806e0bec02e4b838a06141c5c145e9804201c22d9c61b0b65177e0c38035028a05ba2dfc6190bbd166e1c3805c8a7b13ec142857e8363053c13281b08957158c26d85430ae5118e182805c863702b405f41b1856614f4036844f08c6180c2cd85bf0bd206c4255831a872f01441f14391872201541cb4c298ace067c136825c836313440d84c1b889e14fc2668c1a984f12d412c446b88a611aa60fc4e10aed21de60f8876984b09f412c4c2384ca053c610c0bb156d06c603681b0983f163c43d4c1d8346096260dc14f08c5306622a84f702da120224fc5510b09127624e805b093d) (ReplayFast.packedGroup 6 0x375600685e89ba703f412b4dd186020b026e7c2fb05b5354e0ab8d5302b5373628083769b970cac0394dc9814217a26e3ccf309f6320c6a881e69b8b066402e4dc38822104c27c85510afd026602f809900e5370605680ce9b7f014402a83ea8bab00bc15485d49b7b0664251447f89ea11fa2fac30301e20ee41f14187830e17d2166c2a908e60b326bbc4d91aed36ee04c85e8986f0084050805c856b0b8415482cb056a169c2f041d9881e30da0e8c1d103b213126dcc435028136de07883b9019d02d61df80b5019d36d61aa8cb6872f01541cb415582e6050c0aa44638156118a6d9c0ff0206270a6d8c54302b533ee271851d19f536961d689009b47040c6d14d9f820625da3e6c4c10f99204e6d2892712b2087c46a480b810e23023e6c1cd1a36072a3e5c8cf01c6245a3e4c48d10151c9622a872510260acc3e68727890a1f2a392c48f090e1f2415988108e47114c22a87230e4e12343924d9b9b36264417489a2994b367c652893682a3087c0a84daf81ce037c4704dad88a631226d5c31b11d136a601280210399346e22984591a3534ae07b83ea907b025c04488c08e5b114c22a883d1a5620da395c72d0e55369e11586f09b4b369446b821911a1369610d821d1251368e4b6842b12dd368619380729b3f05fc0bc89229b3b007c00e892c9b370bc417689889b33040c07f88d69b2f023404a88a09b2b0cac16147f78fee1fea6c9c01b003e236a6c5cd8b1132042c46b4d8b821a362a6c8c007008201ca6c7cd85038d363601680291169362e087888a927324e44ab8175129124e60c18179127110962128917123a107448a4425884a267421089a0884b10ac21289a68fcf03fc48847cf81fe24523d6c7e70f5a0acc3e748cd91ba0eb446644a189fe128241cc45308aa20cc41d848f107136261d188e691b323641d189789b0f03cc620481388a6115440a87b7901e121440947b58f721edc24387b48e5b12143964d8588a611646ae48579b0a215c247885c9b0b121c24688589b0700340394d8188ba24426bfc02f005623da3fcc00d01791fde22984550ff2121c3fb4d7d8a4614b422a845707960f241a482d89ae335c42ac855b12c135c64b3855d135135be6b78d709af7114c22c819302b535d66ba89109af30d4468e4d77840614426bac42f131135ce2298457058135c648a8429122d35be216842f133935b619082fd057d35ae0ff81990a1935a611588ea9acf24dc474821d12cd359607a8c409ac7249c22e895c9ac305bc0f34d33814a34ca6afc9a30a0e255a6aec19102b523fe4cc89a7075a23fa6adc51d0ae1356605583989aaf12b425a81ea9aab31242fa8d5389be11aa155c2ab058135460c5816e9a9f028c2f44d4d8426069c12c4d4b88de064c2354d4993e6041455b4d4781e20faa28ac2070a27145425685129a8b135c1c4850a9a8703b40674d418a9e160262fc0ef01a130c622a8c308c0f13b462f4317889e0c5c2f586069a7f064c0af4d3d86020b1265cc20b0a2d31de1bc8c7690ef21dc42e460581521812064c013001a032465c4d3b816a02cc2994d2d80be02642f480731a3a0c2c27e8d2c89ef13dc0f34339895a12ec1994331867212cc198431f865a0c7c2624d3981e602f20b2c47302c930be16082bd09ba30ba69bc4a50e13134c25145d9887a14422d8c5d90b610d9610e83a30e110d7e1af836489e713cc2c243e980ae0fa269ac0ab073534ce193839a9a6302941cc4d2f895a12ec19a4d2d89ca33ba695c485107534a602d805307310c762aa84f702da11fa122c31d0652131211ec2450a4e08f2693c0e31a4b0eb40634467864602940088072829305240ad40b18326004c058823988ce056a117c239045e14ca691c0b1017d3486115814302cd347e2a7857e9a3b017c04c8080848714bc291824280c3018405280729a37063c0ad4d0998c2342263ac02718e9346617789a29a2f26544a28473135132e665c83c88c030bd43004151828605420ddc1bb02b1345607b8c409a27067c12e4d1181f60f8c02a81409a1f09bc67e819f0a42097a309c61303d5343605080769a1703b40684c7b834631ea684c4f50989341e0918a4c8b9317241114ccb8176088a62ec2870346317429382608a7309ac29c43b1873a0ec229cc539199534160d182609a071c7442c814f0dc533761438cdc9a03138c2b94cff80a202f267ec4e319f709cc2b94cf9841a09ec12c4cf781761cc267ac4f50aa60b5423e4cdf84de178e106827b04b511860a7853f08c109fe13f826f19be178c2b94cf38aa214f2678c19b03d533be0cd84c48443053c110488398c2131229dc53b099e220a676c05f002d334e29d8cd2876303141e983b099d703ac066488384ce15aa431c58b0b2a220a42fc85f0b2a161c431485f9106162c42f4ce980b6015c1f547a18f421e52673c4c30395339607880d08f4316543d04ce38f4609a43804ce180a6015c0a045e3895a12d42f14cdf8a3214842bf84bd04b1337627d81a30bc51b16362826904ca1b92362c72f04d61b1266dc05107352d465a8811b151517be07680cc86e717bc1b94cd980c217a266bc54d09e615f266ac27d04b5330e1f68cc280f7069403d81ea99a709a42b545d5856a175401f4cd189b6150c2b842bb89ba0aec2354cc589b63312250c1990941333e2db8162999b)) (q (ReplayFast.packedGroup 6 0x115422984a29c8b188464f84609c6b066412b4e0f988601c26fec2731cc1371617d82d887fb0ff43f14d6b8506320a6a6c4ef06b921b61eb819e902f163440b48158a42146471a48118b1a21b23e4c80d102a121c40847b78f921eda6a5c48d090a21c26a2c2f905b534de100882c99ff0c146e24cef81f6017417c830306bd334e0dc8186997308541304ca980ea01dc7128d0d001a014405e8e208bd7003467f45cb84ca172a111c5eb04451d2e26b874a904307fc4104c698ace31a215bc2ed056d13360d38d4a8193010c0644461899a11822eec1f50bb931ce02984a68b971334230814f0b95308e26b850c983b121c43745838b02160c28c84ad0ae5301626b84ed0712131c6618511051a383a441c389066a0cc4697830d1ba23512421ccad082120fe29e851919851d2e1c485108e3b135c2858c050a211c6e2768e148e1f136c72246078816181a36dc01501791b0e27783608c3f13bc441461d8402136465444698ac611a22fcc1991a6d158626c8201038a37ec2b045dd8336071a2b0c1c700c238522a4c4fd19e112a61c484a88a7313bc639451789aa182a279c05300a2095a254c4d70be511f61c4851285a312542a984eb05a211f2234c4fd19dd067e0cf827d0f0d11460048c22879b02cc06943b189b214321d2c19d08d1067e0cf8e5d0e950e7629a83a4833f1e1c0cf827f10861e1c0cf85490ac20e741e684f30b26160438e854f0416145a1ceccd30f0e30740cf83f90ac209b413185350b2620fc1ce84a90c3e18742ee85f90e36114465c83b10e1d12a62b085490a6a15ac29c84a90d861b6c1058d6a99a7320c0cf4c8189f63202611c043017930763c38cdd033d20fe6f9883e8dc7065461c419f908a1e1c6fe826f1a9a39a42c6819f0956057437184d518391b8e38e86e318462162432c2d3055d218642f886110c917262e48cd290bb03e40a045c98b92187a28bc85d105e1c7405d84510a2d35ae05d8516904306446fd8d6a873b0e74410473d84f21cf2737c51918f931ce1bd8c729cdb07940c68ccc9cd70c141c9485f8b26217a734c0bf042a096a733c2011959399607981409cc707f46564e5d9cba337c3c34ab7829e099455b45f383fa31ba28bc535073a0f4c28b85f29cc3138c2bb44c3898607aa72fc4d50aed397642182810b26161c4228551194620fa71cce390445396e2a88e598afe160427c84109caf12f40e5482d89b2072a38dc5350e3620b405d83a49cab026c0404e538aa20a0c6514e519c0e38942884e4f880a20823eec845080e1f72634c4f118d1384e2788e129c9b0bfc1f54b11962232b2725c51d0ae539261858332858b0bf4162449f9c1a0c1c24f4cb98a9232e2677c4e319f633ba723c2ff05893916013802508dd0e961ce83a48197032c1d080b6856f117415b4e43820a27b2720c0bb0c8938fe27e836291b323644be4e3d85d60f6a2ddc123151916b62dd85ac9c7701446c14e398be2173271bc3a3170917ae2f585cc9c6b05b411f4e17863a385c60c4e3380b2127e02b84a6874b0f4c1d2428989f60a2424f4e3186160cd25afcb5f024e2c2a529cb170262294a2ffc33d0bfd38be0d1825c9103220443cc86d090e21e2716c48f10f92b2e565810513f938ae1438d049c532d940808a049c4f310c0394e25814601da711c4ad09760cba3a9c5e30ea511b670c846d05790dc601f85e706e138865ae80ff1595387e56c81051409387607880ce89ef05b427b486b891a21aa70dc18708dd30fe61f8c51079d352e109826088d7352c252846a88db386402d830102ae11b270cc46f1a96055a70bc19905f6129a70ac201197f136428846d9881632fa2cdc7b900da1b621c5c38b0b35384e0cd84d9098938462bb8575095a383e28c857e9a1333f428c84e309da31b410084330a212f76036826513e5067e271819f18fd0e3e1c6838e8f93123c3e445d588aa34222a5c2e10ba90ab601b82ac8193012c06443b18a960ec25edcbdd17b5349606e8d24992700cc64942cd85da0b3223bc18d08ed05460b981509ad713646b5416582f2059269bc3071a6d218e2cb886288d3064c2344df7860a37da11cc193047137060758dc08beb10dc2fa47cd895e1f320ddc18f0375030607980c09b77017c6dd42ab85ea0aaa2a6c2ff1ae513ce2a684f298970bd46254c35804a30d2706c30707d5322e0ca8c8a9c17063c0ab4e09832e129a703c0a500ed381627e8d1c82a705e422e814302a5380e259836288d311a40ad4e01815205026ffc0fb0281181607d86049bfb21142c388429bf712b425e81c688c7065c2314df981520e6a6fbc5090c1937d61a8809f0725324e0768c929be7153c6514b1189ae0c2c0e88b109be3115c22a852d0a4637be1e28ded85ee0b620f6c82908061f8a0f2c1ed097a07926f5c281048121862c68860994308346504de989fa0d822fec5fd065d379e22b845300b20b026f2c1fd1909333e2908240980b135c0cb850918ea0cba545ca8b18160cfc60245fd89ca17a419843db8b4617f41ed47118abe087438845af999e16ba6f1c00302a5378612280729bbf0cec68e42d785ee0d3416b4da1814a36826eec351013e02026edc43f028137661a6808093f304144fc4dd7887e03ec1f541cf860e375a0e2c1c5096a073a2d8c0c70b620b3a6ebc0fb186d11de23b84f10949) (ReplayFast.packedGroup 6 0x16342c8885a8d93206c40888708c27063474242f3890e121442542679d52044c08a88ae8393099c13b86130dea114c13386c910c61e7c13b881d0c2612dc26084af08aa1c143c5876305e607d40e48cf1013234743af8539090a1e92179c61304ce09dc43186c90ec61c14229879f103a0bcc36a486384ce1304297827704c11d8e25b84c108aa177c68d81e68ebf259c6b382290636240237ac4b70982114c22a8cf903ce07f424e42f3829e0bcc37a4741845a23ca37ac927126e089c67c89228d93184c36484af0a3a1bd42b946c98c261db436481fd1c951b2613382770c2612dc26084af08aa0bcc0f385df19f2143449b8e4b0d921db2133c2671d4d1b2630984530d921d7a37ac26f0e811b2667d86c9029e1bd2133c863103a184c133828d12fa1daa133c6130a3a12bc2b9876d08aa1d8c229875f103a1dac2438c5b1c96080436482670de9392e309876b0b261d9a431c45308aa218c753828d03fa0bcc725497d92b6156c4be4eab88aa11640c4816e9a3334644844ea991d6048c4584ea79d4e09f43c94ea78c260bcc25b84c103ce33e44c24ea38492212a179c4af0906182c1794e4b893a261267cc45508b225660c6816e90c733e44318705103a2564124885299f314bc67c8cd50f571c1413487aa9ad323bc480847311ed34666b4890492fb256c4c2855d1d260c1c4be4c5b92b225dc2ae8e93060e25ba40ec81d1a32218e2978cd4903f016402d8256903b36144314819903e207440c48639c96316c17984c1095e346443181c7053a367c490486390c634663098d51096e130414b8ea290c714747258c5b05e612bc2b9897710c61b5262dce4b18b5307622984570a3a330c161487b9d52264a435cea712250bce435845308aa212c60e887a85e3346417982f11339346668c89a89adb114c22b8d6c9d53268c23989429d4f2414239892085db0bb4179898a9aa3115422c8d50925f261c22e892e91a324c41d188d09d4b227445183a311151ab635689209d470a2c0f346e790de1b9c3984e4b88aa114c0cc86130946314e02c825690c709ac3d546138a3a184c4318c7d18b6392c0cc8e8518a5316e25b84af18b53a861838e929d33040474c4e9783323a12749c1971cb9323e22984591d25218e72588630332184c2578e850be5314e25b84af052e1442431ce4b0c26218c25b84af191d218e72588630c261304297845312ee361449b825f18a63a8474b87369d433a8436a4c53898212bc6294ea184ce1c124b6c89912d60c544b64e9f911e241c0d689029d3b240c484821912153a6608288ce9d2b0c1c72e4e8f80aa014c72e4e4b8c2607f414086130a4614bc11f84b708a612bc22a85110a1a0c140c684a29b570a0464442bf86460afa16dc45508ae0eec16d4d819246117449f48638906184c25b84af0a1a07f430942418a4614bc12081d304851ab66c089028c27184c43588630a4614bc22984591b563a3c3568cfb02ba3a52356c8631d1e36ac291852f08a61ab4120823f18920c6c6b346ad8d5a09ec3d54dab9d1e218c291852f1c963a6414d828d1242090407f8daa9d33116474c8cfb08a6057449b86c7096e13044ab81ad11560a0474dcdbb03d53a6635687369c971ab439b8cf9895e392a431c6ad0c26114c25784550a3a127443588630e6e1cd42b98cfb0d8e361449b851d052e357c4ab8599035a1c844558cc31c0d218e309886b08aa114c24e88630516261414c81171241218e22a8453093a184c4358d85126e1ab426084af0a3a33e443185731d2f21d40a786ec90c733ec3d546ad9d2e218c291852f08a6361462486ac9d2f21ac30948638ad2184c229845510c6359424e88e90b263a0a431c6130a4614bc2298455093a218c74acd67063637aa40ec5931039371619983f490ff115422b8dc490d71154435848f090a21fa435c45308aa21ac43941b988a611640dc8e93831e0562373c14f0dcd3a46499845d13193a3625f8453095e115c17e8e8b866a0b0a309c45508a61274140861308a621bc22a887b1096121c490811713091abe6b8884a8d5b0a0411f461388a621bc35986af08aa21ec291852f026e3a2c746828f0536090411f80ed1d1e212c2438d7112ce1ab40b584b70982184a358c09b03d51ab614d845510f6114c437848712ae060435686b105be0c0c4d180970b3e03844748dc107ba319a747c45308aa1272746c4c119f21e92745c45310de115443d84c1095e12744258d850e62121c49b8921029e0a6414e81c70dcd2e8e10d821d17453a266df8e8786060e62404c809108133de67b88189d0b0c1472e4e838e6a02ec40e4e819d0210bc2168c0890f321e442585971a9621f243cc5950b3221e2740cb8508522dfa25ec4b5097a1432431c7370b261cd240dc5870b12212a40bc81710352186430885f90be218c420486190c222164208591109521862c7886090bf202442f85991109218e43188869013067c4044c8d8606323273fc2f700b9380e0cf8840981b12b470146738b1e067c3394c07981a2a3419f8c0689f313e4185836698f313bc01b8031061631e273ec2f906060d7273dc40d197530fe2938c3e841f155c10785329cf3163c4254ceb815a33aa5f0cbe115ca0e8c5f74e7784e6131a73ac40b0b0139ce08a8a7e9ce3162c4204e3f861638fa734c2f705b539861428c889cbb))) (q (q (ReplayFast.packedGroup 6 0x106c07183708b43016c6b94585800615ae22984571b291346229845709a20b0c29bc2bf0656267a268c4550676312c19f84cb89420cac4cb44c9896e114c2578455093a3a4c28844a188a6115c16142bf88a6115c17e82be890b3a346b9416582ca268419f899884b3000c6b687d3183a0962227c48511fd0966260852f095e1f6c227826b04c61dd436b8259052a072a242c48507520eac47b4485932a0ebc47d444f896e114c25784550faa1f5c3ed84c90a6e15ac3108c9f089e120c24284870a16212a245c2fd1ae512266338d7288c7114c22b8dd087c70f8c6b9437388a611543f587e9090a122c1b943e38602248448b8915096e12bc18b424b935e23f42ac83ad0e5905961a083431325000e4c6800311b60c6c0b2824b122210d44c7812711e90c5e28582ed8ab2140442542e78a4614b4019803707950b7e0188cec85030c0c1f1425181420502125c00311b60c6c125424d864e0fda125c11311e9090e2148840831f114c22a885682e71fe42f44165931a0fc44c6813102ca24440018d8711b5059667d8137020222746ba8163864e381a0b0c0a10bd205460068d388263380c3fe411f895e356a056c45508ae39a2001c7e7026202b44a7800312ba12dc257811f131904c6098889d014202b4001895d0172114c22c8ce10282035c07680fb127e23d4121898b02b608ac2ae81608263042c088891112d60a3c00180ad02162444098815119c2035e25b84c108aa11640b780d705021ac2098c98d02162444056894f0006257425b84af023f110421f898913161444283855d1095035e291852f028203b46f540ad815a2274085811110222442056c00312ba115422c80a30fce02b449f81d3031205bc08f8979048204c4076898901ae050208fc11f0006257468d892d043a058c070801b08aa11640c4816f044a090442c85a30ba61e7a08fc02d0052047a0b1c00312ba06040be894f1a3624b2098c00312ba025c0458130823f047c45e4131929e22f4056811f83aa24fa086c4cb062d035e29184b7087616144c740038006041444e40038006041c08f40039222000c08a88bc800724440018d790232263a001c0030b66006c06b893f005a0594086894f02ea058c48880df1312141c098859e82c7043406b829302a312dc26081e6823f0a644b5410d82c6043445e811f0941043614e891102a21c14086415181ae24fc00185b31b0a24b444e8151052e25aa0a8c1af02a105964c4845308b2025c0458091129e22f444e870503761d8c4b5892d0352054206bc1311312035c04b808b129e075445e413185be0bb206bc1311aa208d447a80d70496006c2d085c304a207c44a741319aa208c44bc823511ea04c44a781d5049904c60bd8d851259000e0018d51046a08c447a812512f1000e49f818f11ea035c0b9801b005a04c42ce8165000626220b2c097012a058c4a74003831e04c447a893f0b721784173830305ee0c144c5898713220eb40b2847300060b3a173c93f031e23d406b8173003600b42d581310b3a148c297852908aa1474231898b1afa0ab44c382e71a4d118e49f818f11ea035c0b9801b005a16ac098859d01fa12241d38463131e10dc1f1448981ae031c173c22d12f20a44244894e826323d422a845705be0bb474b899105ce261c16c8349069a263c09888bc85db114c22a84d0831f063c4bc82ed0522253a176c18f12f20bb4244c0930b490bb649f8175031e25e401685c100360bb42d4859c85db114c22a82df05da12244c845a981be1696149891089a336f46cd44a1852225e20f8c0970a0e07c20c7c18f096e130413b81e6891312840f8418f853a0a5c488810d821a25aa0b9c45308b205cc0ba892d129e06e40dd818f1139118e1d3845508ae0eac1d7898b1a8a261a128c19508aa11640b781d3046a07544bc88f5049b04bc45e424b805a00ac49f823511e9063e088896a82c70a744884161925a236c10e86f2815b05dc016845308b2092c011816104a21d7c05684891222029c079881d08c6134412688f50ba2174c2d485a502c600040a185a3125a063c0dd889d010a22f40188c8d00ba262c17b8d25130d12261258251015a1d7c0b08177005a114c22c824f0ba2174c2d281630002050c2d1892d011a06ec44e4463849603ac0198251015a1d7c0118177014e2074268824d08c617444c885a502c605a40a18473125a261c0c78e7e815b039406d891111ea02b469c4251849608941158ceb11e90586123816108a611543af885911ea090c115825113221d74244876084a3216447a822b05be114c22a86170a121342125cd1b049608ac47a825110b30b7c1768e931321094668d824b044e25e442c891110b6236c496821d01c2364c0bb802d0b46174c3af825090b7021c0eb88bc85db0b7c17682e705b6261a42ccd1b0496089c14a89788497236c0708177125a050c10e81630b4a174412544d182ee346c496814302c616942e884d11222207442c88db01c2092a42ccd1b125a1344488881d02ee050c0b185a50ba20c6c47a80db0f3f1d7c12644d193120254072892d028636740bb802d02c616942e884d11b361e7c127481d9a3624b410c8811853625aa3afc75f0f3f3a4c183855d13151d8e02f8d4e8ebf156c4c8470580be01c22c2c2770b0a15e40e446f5810e024c45b46d58daa212c2c788588dab) (ReplayFast.packedGroup 6 0x225c45187111121027600e888f010636e204ac08b114222a400e888f08760e9c1d688a301f60a0201dc88d0076049c454403b803a223c04188a501e636e200ec08d007600740438889022e075c44d403b803a025401d86d703ae045c4bd403b803a021c04e803b03a6045c45d403b810e027401d88c305b622fc001801d0586232c22c8453037622cc22e8455116a11cc43382c30ab2232a09dc55f10cd00ee043809d05b622fc001801d0586232c22c8453037622cc22e802101061154181803b115e0cac45a84730d3e322c12088b904561d6a01dc3030276000c043809d05b622fc154801d0586232c22c8453037622cc22e8021007a020c2918455006603c4645805d1172062445a84730fca00ec2ed82b706260e542fa8c6d0bca23240e48401059d00ee0a1803d007616dc2da85c702ce055412484908277021c04e82db003a116422981bb1166008425b84bf06ce0b2c2fa8021013a116400e84530376021c45982db059600cc19d88bf00060b0c465845d007a020c461813b057222d40c4848500ba22e4075836511590ae600182a908ba0b342f085a708560ae209dc37d06fe021c04e801d0586232c09d818e85970cec04388bf0006007416188cb08ba148c2968453115e0b2c181837d11860f2c1d6813b10550b2e04388af00060aa400e82c31196117401e808308a611541a688c31afa0eb416588330d0e178423985a7116a0ae475581890746090402e80f511590d3604388af0006117400e803b0106114c22a832b116a0b3423985e50d3e16dc6458d2111710cae01a8eab1916090216dc087013a0bb41a4832b010e007404e80030586232c22c8453037622cc22e82f705da0d2446482db1186108446188cb00060d34215c3a3063622b21a6c45308aa20141c087b710190cae464811d115d0bc61a682ec857f000c158892f08e6360204ec05f003a0afc04e42ed88aa115c6f642bf86a2046415f801c85870c1425042bf822e075c4c0425985520b2a00ec0930dea1cac04a89511af204644aa400380061534001845308ae374400e407988a6116449c81bb1949007600e82c300f236146528d51046a185c6c28ca51aa208d40bf811311d9007600182bf00f2114c22b801d1b2a091e08088a2803b000c15f8d6d00f204dc6b7800308a6115c12c8003057e35b403c842b057e000c6b682f105860cac2d180790b0a0404245807901ce091c00e803f0bce000c6b68dcd1141007600e801905d9122e39484851afd10ae04186d71b2e017c6e5432b8656122c455432b800615ac15f42c380060afc229845709160b0c6ca88aa8587000c15f875f091601e43838d6d05e2114c22b82c305560c4c195889f1146228444b802f0abe10ac04a868d0636222c00d87408d1b227c01788a30a4614b41e5888d075a1a341ed475f8ebe060c0c2817f1296346c493475f92ce06040be89571a3624da3a0c03f0bce37322d1c5a30005122e0808078857f000c24582be88c7066463a42ed9122361444b42bf8006114c22b84af057e12fc74542bf8006118c15f82ec8e5b03fc471446388c6000a395c093011a225206cc0e701b223ea394c02f005a2502391c373132d1c1e07386f381ca258236bc09510151ac60cf87068c2f044c48045c1935236944cd45a992761d044ad44878e5a20e4246848710691226229845919c2056a1f1c4550e46185c179848f0e51096618982c280f301e400183e3091609620acc921096e114c257845902b2323c0c889070a1a242428184888a6f066461c44898ab6212a1f1c0030912000c2e083e30a9a148c25b84bf0a5a114c2578c1d086a15f40e484630a160aac1e2835d0b710f8e2a6845308ae0f8c6e885a887c7379c25b84bf0062026c1f1809908c636ec38e81f5096e130425785370c42212c6b882930532079c6d681c68c4314046af43e3895e12fc1f142ed895e12dc285899f135e0bb44d2461788aa1cac391418f831e2102300c3c90ba303b40a045c18916000a2dcc45308aa1b2440d8827134e26c42ac82f310f916a646584af096e142c46182ed118116962ac884a8a13148c25b82950afd132e229845507121272250c45308aa142430b4485846a35421f1c33509410dce4d283ad11f9035e288849c80f3000c06b8079057e09662a683e280f300a403c84b7097e114c22b888f00323a64042854d1232245c6b685a31aca2ddc48a836112260b0c6e88909067e0c4c49080e90abe0dca06bc079000612dc25f84cb090a15346b685a306c216e406b8d730636319c20d8435089e059412c44d19ae2221206bc00300f212142d185b9097e35b425b8361004e148c296852f0a5214742d284d1086a035c60f80471ae513460018d6d0a9a16a408288a31142134445445a9800635b42a688df11ce2384268c33f09a1035e2d484850b720a6c07685230a5e33840688299051e035c11f45b98b461534291852d078a10d424445ab8b4216a62d48107020a22622d4c88b0212235a2d0c523096e16822d2c89f020a23722d1c45305551686147857e89a30ea420e8258849714b429183cb132e092c4d244cb80f2000c25b84bf08aa028415f84cb189618041b184091bce0502265c0030996000c22984571b2a153422984571ba213442508537134a0b8c04583130052114c22c89af0b42056c499801d02fe35cc6c38c6711c6)) (q (ReplayFast.packedGroup 6 0x9f40118005019a3904568813315310b2e0118e4115b10b1e31a84cf0b910ae66ab85f2856f1aa42c686b4856b150c387428184e6074a125c5870d29074e0cd84e31b5106ce20284070ccd0626203866882cf11746f182b682ab154430d409583663362041c21d15d100f61418e74807300f401c8083012a22bc04c8dbb02aa23c404b88f9064e23f20aac45308aa080424e4095807a022c04488f9058623c2041c083007a00e404a88f90116025c45788f11b7633ec480845308aa080409dc879031d0256041801d007a23ac01c8095064e343467d83f6812b00f447e4083803a00f447582b9007a00e400e88eb0106240400182b1096e12fc25788f9011622bc04c832f087e0c5c47d4083803a00f44758083087e23f2041c01d007a23ac01c80030562148c25b84bf0a5a12bc22a8457057223e404588af01320cbc21a83c91b9e0d7468e403d807200f409d81550106025421d84410886113c0b383050942132c04c814282cf000c29685230796114c6b887fb106e0acc12583890f7d020e01c813b02ce381c1938dbb028600e409d81671c0e0c9c04185e9001a055401e845308b206ec16182411d5637fc04e8d39015a06240e9896282cf00f40418dff02ce04ec01e803908a6116404e80ad134a265c1b982b503760b0c4d78d8705021fda15ac03d056a12bc2608489038d0ad609d809d015a059c001803d007206f44a989a5132e02241b988c501320c4c15a83a31b0e238a15ac0031bbe0ad20b3ccfb0276093401c4155807a055426084af053a0a646c74155807204ec70383271b7600f414e814392a60224462413b807a00e40aa82c70276050c296852f02cd0b1e00182b1097e12bc1978099133e022c462413b807a00e409d8d0d055333ec1fa413b82aa00f401c8523096e114c22c813b03760aa41f6843f086a15f40e4829b10260b1c14a82be858f1c2c2c3870c857f148c25b857d0392000c15888d90af236244d342a9827609047558039007a12dc26082a90ec60a540f742a999f60fc209dc155007214b4297813b02cf02dc01d41559b0e00f20a1c29d027720f445b808b12a100f601c801d0a5a1304297845308b200f448a808b012e22c448381d5007606ec38280b704be35941208e9d1a321bba01ec03d007201ae01d8266807b007401c800d1b42246201dc02108b2115c16f40398076050c01c808f003a241c0418e65011e041446940398076021400e813b00720894755829d11d622c4482822d03ae243201cc13b0076021400e803903aa0a74458403982760554161806b013a02b400e8039007a000c0b3829d122e21ac48982a9075a16c20b3c13b003a0a74475413b82aa01ac0a1801d0276090475582c3013a02b468d8d7108a611543ae87610e920afc2e0413b84823aac161809d015a3464165813b191e35c44208167045608a414a893c82cf33ec22984551202080443c413b88a611540e988fb120235a40b3813a83a70b1c0e942cb84823aac14a85a8858f000c1588453045625044a48d81075a157c41b409d8a4614b404e83ca8503000c22988d1074621b447488cd08ba20da0e9c961045625120c4c00308a6115414088d103a6345c0c489a88503114c22a87450e8e1bc415f8d6683a7000c1d1886d119a1d220aac06b028600ec04780850122007448a88f9118225440ea8943053a257c120822b12be2674257851d053614242b981c90aba39c43b4406b8076023c048801d02aa24544a8829d03a60be401d809102aa023c4a88085118207544a188f9096e114c257895f048208ac74989a300d6142c2ad82f30eb9074e01d809102aa007448a808f12a20a74750803b011e02444a880851182075443d806b807602440478951010a23040ea894311f2000c15884bf095e0ccc22a895f048208ac0358742831311743ad41558286020c6ff815482cf000c158845d1b02358c11588ec82ab0c0c01d808f010a007404180030562114c22a88b1120e00c417882c303aa2414435815519160094356869c82ab2484475845512120904115855b0ec1050e01d801d02860554221843d123105560478091003a148c25b891512a210e44d0857d039215e414a897a828700ec048801d00060ac429184b7097e14b422984af0a3a050c1e583c9081610240e482ed10fe0ccc48a89a3086a15c40aa41438076023c00e81670286074c140818911d60ae622088fc8503245c22089a483a7000c1588523096e12fc257833707120de41f684410866241c2be82c30b7207220c4c41b011e021400e8039007a000c2298455031222c448389130586075415483ad10d60b3c3de88330b7e0acc2fd83d8831310ec22081271355050e01d8091003a245447c899f086a050a0b3c03b010a024422a8457015a0b7447c88c106b2050e09389a0812b110c0a1403b911a00ec04a889e82ab142c39286c8828702b404ec2f71af9025609281231136222417888a1012e075c44a403b911a049c01d801d111e22a404a8889013a228404b889503aa224c0aa8143086a22920aac88b111a000c15880f901f6346c44b82411d4a224410e8da682870074447808302810276454801d111e0254444803b010610ec1a88dff058e148c29683cb0b56105a04ac8a90076223400e888f011602244508895012a050c04e88a482870b0c455888b00b203e407d8d7d1a36) (q (ReplayFast.packedGroup 6 0x2d6c0898b268cfb04a40918b24885f109c217467983b2192233ac675022a044c51646759526048c51746738a022caa043c9ff0a0227ea042c087149602144f0466996b614045b04663959a14045644087811a021c4da465d8cba1adc2c686be8b2f164c2cb88408cbb13fc40d85930d7507a6556811715d5019e0d2806703d11966044808f1365195e2838a2283a721040e987688c9313fc42f864906e519562838afe8ca7182c0fe8d568c9f12bc25f833282eb193c329818302ea2eba329c64f175205e45d9464f82ee06140c08baa8c9b2d640bb8b648c97086c10f8b928c93106c2c8885e8c8f164442044cb842a132a322ce03100d043e138810f1b65190e425836f06da1eba320c55307950b7e0838109137909c64f28270859b0b340948117024a28da166c2cd022a044c51e42db85b60b7c089811914910b6e16f82da8c7f2a6408289d68c7b3384153463b89f615fa15bc0f901520ada26fc19b08a6137c26241b5836a051e0a381568c7334ec6a146379d461d3216fc11505bd18d65b780ff15dd18ce0618113195d18be0828101155518b60928b1a8c43188472788448c5728a40828b0689eb0c2c27a83608c5300cc01a823c8c4f00d40c6805c870706c43be437d87060df402e442f885e10b460541af835e117436e45b78b6e1b3a312c503177918861ff83fb1051187e1f78cd08c3705ec30a460987fe326a301c2e10c2917ee07080e9160517d65b885ed82262d02105c73904161bda2f5c6fb04161cea0efc1df068e13122f2cb9d1786087456f45e18b321cc2041c08304fe1c622efc3ef1cbd020e13784ab0105173e573821d174911862cc87588107343c13f826f08c2212442982650106008c427446184fe1b82041c48f08c218242e780830ea5176e02c8cda8bab165c39845cb832a06440e2432386460af22e4c0a5036a310c6f045c7805634941728cc685030dac140433985560ce22dfc1a304fa07aa2dbc2650e0116d665683ee8b6332b41f940238346135401145ab8b2239e22d4c26f098d11e623c85de8b4701d42f580768a2b13c470a4005800a14522c2c00519dd15ae002861e871700141c5438f800a0e3a2afc0051925152e00285d483f700140fd4547800a3252103c005040d14fe0028c608a7300146154017800a005a02ec00500b913a66d8857282cf05fc0b344cf9036205a265c531187d12860cf877a892314fc2e5403d8a9e00f21b4c3690c41083e22c820e8623027c6ec425985c20962034c31100d110862a78e74873f0e7c4324211850a1082065c2110195122e26b8882891335cc61744758a82332a215c01f0a9510860cd8c80882f0014183819719290f0e39a8e830dd62adc439437f822a291a1b9c58d10810d9e1858de886cb146428f83ca86b70c545ba4345968e0cfc5a54317806e00c45c08a57067e2dea164c539195a065c1bd84ef06160d7458882fb1cb908be1ad8355098903be1dc8ce4816b03bc05a822f019a03441e18d3a856f001467f42b580aa014c25242818a8e13a4164848d08ea17b41a2424b83ea33c40f28c4f1bf5020e1058249010501fe044808f137101a60d2807f00d108860d181e683ef138c0e281cb028e056a0e9c5970b2a212a0a7c14f085210b4556414f95f610bc55740838a7e0882024c049179e087c56e404f89aa13b4286404d89aa1442025c21f043a2802024c2190105009e05d839c804b14ec3018c1a804310cc2f94005800a092c0128021050218aa012c005004218cc0fb82b68043009c00280210d6a198c33984a906c9008615a8027004200941378652804b009c01082b50cba131c15a84170d49008e13e8c7e804301240108023082e131c31d4023804201240118025156e02ec210402180420124002814f0c76105c254837e80430124002804b0c76008415a8023004a013402781d3094e0d9c55f41d383a60012025c26f00920ad4002804d009e193432580bb0096129c0e9c4a90ce5012e01180250a2e2afc2478654804300841f6867280430084012810513e90126321814f009209bc32b40498c86099433c8023004a3082013c6970856012414080270c5e06c43214027850210ac15983170096008c0128027009a074c313862904de095c312824915a62e5410f8bc483a710ac18b81d3036218da0e9c42b05660c5c002804b009a095c0e9863904fa09bc12d852118fa0dfa0e9c025004e092424440498d2e10ac18b82b500960134352864703a6012412b863f0c5a0924011802100da0dca244c14f172910ae33c8421800a19341378cd50b1a148463e8674862f0c5c66f864c862f01340278695056a008c013863d0d2202ec0d882b30c5607dc18b84a715ed105e339800487ef01b405d89ce87b315742ad8c1486ff16343204373817627021b3c63f091e19021b2c58d0b0e1aa21a6c02b19910cae16a84a2862f1a4c247869085e3053c5ee42ed955e04144f542df8256048c58d42db94ae049c51b42cf886215f2166cd07161d0b2e7218ab0858f2dd471b8ab084e3270c0808aa8800b001432741d38ca60ad432c400598ba0012024c27103a5001663d86490d7219f432282490416013402582570a6a008c0028e4115b60b2c1638023004227040258049159e36e416642c784c609bc13682c70d790b360878aa6800b192435c867d0c8a0924026804b04ae) (ReplayFast.packedGroup 6 0x1d4c35243678ac615bc1b683b506aa0d9c1f7436d87de0c2c0e88e3e83d307a41db853d082a07a668a8085051a350414d821703d20dcc2cc859106da1fca0f4c7c303d10d4e1698016869731c4324433587e20cd210bc4ff010a0c0c6ac828d053634d41858353042e158c2708328842f085c042432983a20b3210bc4ff060619e46ac419f82562932042c085065215341a584ff06d20c0c6998d15042e33ec229845902ba0d4c0cf83031bad067e229869d033e185a1a9c3031a8d0d2e27f80850a9a1474257845508d503c6230876a810b021407880fb1c19076e509810515d505fe33e881681fb0b5427a40f189fe0214183832901fa34cc70680f106961d6a07ec085060e13fc215849f08ca0d4c70680fd054a015c25280f10aa613742b1875f02fe076c29e841483b712040ed822e89bb14f4324442b86a6021470684ff01e2127c6df832907de137419983250eb50d4e0428e0d09fe0c1c02b84a5093e36fc1948e890f3e076424084dd064219242b682731c350d2e23483f0864b0c2c65b417f8d2a05fa10bc3f1065105fe0bf85070d3d067e2818724810b13fc32c8303065234cc6eb8d2b1b7e3a241f580fd01e20c94042839b06420c4c06a81d905b61d8433a83b50a0619cc10b8841033e10aa192c30307360d4c19283f10ac60d2a3e1c3730ce716642c88e828cb336fc6ff86728697077c1524217842e0d2c38543639022247c096890e86530ca43e18329023e13fc181867900060ac469882df07210ca6194830709fe383424f805719a2129432485530a790d2e1a8836286531dd432c84ff1d120c0c1f580f101f607646df839b0e4e1924194830b0ac615c43a985190a3e0d2a393c35106fd196618183eb01f603dc32c46a58e4e0cc234ac17f0a0e1a52339c6690ce604641dc862489970834265439f81421a92128c0f304a10c8e17e8322861f0c3c1cf481d967e049c5fe481794c2049451c48118232045c4c1480d91ca03fc48d43fd8fba0ffc1fe475398861d4a1b9c3731011202e01780291501201e57c8105143d2016054839886970d2c1e747fd894221021b1c09f1d0d05ee25f84b706c505d60ba817a8ea71d4c2f4462597821894608472799a20bfc1868e46898713f42618de8891b123439344699a3a02646dd830b08d1100642987df080220923fdc4ad096a079a3fbc7f70ff6040c55847fb820e1fde57280ff16d11fae6148cd904c11fa65728ad904322af21adc35b13d91ade13a84cd0d6d1f9e519810513711f1e6148cd904b91d1e3e381190e8d1f1e58c812717111c9e39387c68d772a3c0948bfe8d4b360c69c446b860e11ac24e4343868630020c1c1831979085e35282168cb3388428186ba810b196404247e582320454548434386862a123ebc10101fe27023eac6bd0a0e1c9235ec6bd01fe04044e546bd8d7a2ab20bfc17f16bd1f4e679816e8f5f00346db46b9990633cc35c475b8eb60b323aec28505990c3619884e119a20cd418682c08eb70a343af475389ca06dc26247258e4a2a92282c6690ea603fc2824659812619623a2c105020e2832395c72b0eb6290a395c12902462cea385ca5902462c72331c7970b321e9a0e9c5970eae13fc0e9418387c210c421b870b050a13fc64181830f5e198c28087448e1710e4688468d8e561c2c5b446738cd2044c34685070ce51a36334868d0a061d723e7c10301fe2ba2331c74316e6049458e4657820228aa043c0870a06195a0e9c59903a50d561aa81d08cab198c28186548eeb1dec3ba47c392a6141c4cf4763949e04540898a3e8ebf1d843b1875e8f7b06f471247af99e633923bdc5070ef51d163a28b7e8f3f0c0c1cd477b8a022efa3bacbbb0a06303a3b1c1150226141c521475f8a0e1d7a3b0c761022a044c51c47619496048c585475f962a048c528475d82262d32282c6630a0a1952165c271059518ce3e788de86ff18cc1bf8cae8ea719a43a980ff0a062bfa3adc12514f10da66af83690a0625423a9cac901fe2d6a3a4cafd020a2882334cb830cd11d1e0898b528e8b044c5a44743822e044c5a1474194ee0cfc5f4472b82060404506406580ca0202392c0ff020226fa388cae9020a2842197c4af097e0cba16fc4af097e0cda10bcb1d024e2e2a0c1c307094a015c1f3417f8226060a0bdc21702f62e3c0bf8bb284e303fc08089ce821f043c16f8270885703fc08089c7139227044df818108550fa602d83e88e1f03fc08089d28e1b3a64447810101fe222a385c10913d91c1e58c812516dd1bd6007815a839b12bc26081cc8de317f403946ef81fe2b8236ec4b319cd1b5e2568e56891b123c24687c28d771aec35fcab5020a27c235ec10513d11aee07f8b0880cb003c0328d608d7313ec66646b7842a005a35acb2d178608b45d646a997ee04ac53c46438c862102299c6a90a662b8410e8b9e8d5314cc10d8219157501260248ba68d27352c71688688a672e5c56a821f178d08ee00d801f0032271a0a4cd53029214ca10bc17b0d25052e0a5823b042d1a96089811916a91a7e5c0812716291a763568e9f0db91a5e00181c5112a25344ab81af1249188e17c86228d2b044c08c8b4a83070464594417b830605ec0c0817517351a4e0ba86928a671164299417582e235540ba469382fa06145c846918d222c7c10f8b2c8d23086c10e8b208d1b))))) (q (q (q (ReplayFast.packedGroup 6 0xa14152406f882a104c08d8ce118ce0944050885d1bfe17440378d0d19b232b4430856309c2067461884a50cfa19cc32a81c3909606de363855d0ed501be08d80a10ba237fc1288413082a06dc2b1846919fa33ec6fe85190a3e14841f783cb09fa02dc19382d300dd06de08d80a10ba210540db828f10c232b41f980990d4906de08d8251082a218465684ef0762136428883f30ac235ec1b085c8823710540db823104ea070c42b8dbb0826168c33e867314662ac408d842d15420ee458045a390ae36ec0b1867d0ce6053c2b5c3b90ce9070e24f8cad1c0d06de118841504e6070c0db85a310c232b4317887d07e6003c006880d0e5a15aa2d1c23104e61054430887d001a02fa118c413082a0a9c15185a3095621bc42b87f702c6127c3d8848119ea08c43ff486f895611a41538dfd1aca0fbc733832701fa1ec624e87b10a0a21dc17986d510dd168e20a88810b461fdc44283f28b47168c442ccad10c1220620a88810fee0fcc441ce6710c122061538415182e0034430887d996a32b40394147828e315c0af485f87e21a923a9c85f0ea521ee2db87568c830fcc26e86d285ab0b54320436191ca041c4b9419d813a0d3c122406f80de0c2c18f8361033a00dc00b48798c6e1c02438ccfb09c637ec62148598ff631a2339c6731096163c67b481d895607da3ffc19918a6129a36fc7150ffe207436f483395a2041450146c795ae156456e410389561b1c24e87b10a02212c2ad810310651e6604e8d6e8c8f163432342f18f320bc438a46438c8614ca3ccc5990b1a1e623b3c84b0b6e21c46818d488d6b216435a8b3104562ec2365c76710950bb636582ec90eb212c3ca88718b1e213a2f0c725034e1af428385e08ecf163c3d245e1909617843ca470f8d8231022f0c5e10b1e09243b346bf8e1e1afa436c7a510361e8a435c51f0a5614942968d228edb144c28684ef07251dae2ad8b048eb31db43b585950eb121a625a8ca690cf13bc60685108923163c2ca887509221db2432c1011449218e2b18cfb012b028c04a485f8212041c4e0485b820e04244e948598d6a08a41138b22812b02547134857988202fc0288dd4908f2f2c0848a048f732a64560822d15a1040e08381028f53022404b8a6e8ddf00a42cf46d38f5228321a1c2ef05c6300a19ec343067a0d0454046cb81fe04044e646c78f721bba26ec6d30d8e13721b7c53304ca0dbc365483d941604145714839805a00a452e46ef8dde2d9a081c103154d192e3258ab904322b4241bcae1020a28220d6c04b035a352241ac19302ad1ee6081810715591ec63dc87b08d631ac44204833959e03fc5b140c9988202fc68a80c890572b8c10e8ba0905339bc636482797e20eb459c47c195ce041450740958146025418f47a9820a2b9239bc9f9158d1cd60828b008e67015403945e18b1e1782381c7030b16163c39942f18dbe211c17887c08e071cdc2ca87348ddb106c43080830f4a16643d446d38e061b1e13282690da509ae376826b04d21b1a412c3a9075e2cd22eac5d50e6d207642381b10f8111b603a80771c0e1ef47288011001e0154029851309d611b4251481796ba04044fe46ed8e6e099437648118b1a1e3a349c69311011d3e2c3874e8fe7161c3ff47d98b0e1f623f8cbe717c60eac59947ed8fda16343f847ef8fde164c3f94809909e164c42947f984d21bea3ebc3ab07522d123e7c4e30f870fbc2bb47bf8ab2156c5e841a78fae069a3dcc103020e2ad23d8c7cf16d91e7e5bf810114411cb639689188f2f3664485466981ee1fe2085c91d11ce042c454462f98f236422e7c5cf1799084e31789e701fe27120d3caa7020a278a043c6690202021a0a6c1a7042605323afcbf50ab62f323adcbf70a0e2eda3abcadf020a281a3a9ca01020a2b3a39ec655020a021a38fc26104e917d60938b0c8bdb17b42fa470787560ea458946eb84020ec2327c0030562193a1ebc01b0032270a1eac3d507ad1b0602c80510731012e4e1804b13e50f5e3d883d70f7d1a963528a7d02462cfa352c129024a291a34ec69d167a048c53d469d824a04a4522442f885e1b02316c62d0d4a049452444df89be066c64b442f885e1a72360c42f170e108c5be449b89361bb42ca86ea8937163c2c586e88933126c24c805c8c5b04a435245ed8bda18b2352ca7f02462d0234fcb53024a2072188c3010c4d0b5e188801105ad045e08b8e728d3b10a420f8b808d2b049c0968b0e87ab0f541e887b88bdb045c2f6467d908220242c686448cf31e5c13486fc8cb31cf43cc4245814a381c66c824488bf080426c845f0396172c0ce815a8b7716ec3d2461780aa31ca2ddc2790e9915360b6823c89eb068c13e8de489bb09ac360442789ba107c2138b8489bb304c2168b8889af246c08088a689772bbc0828a1689230924248446b88d62acc08289ee893f13bc026446b81fe04044e844658eae092438f4461896e12bc264850a885713b465f43b78b762d4a1b9c4f11cda1432049c7070226045c59f408d811a2d7404789ec811b024c04689fc86db0c1c181851286cf00c40198266869700c401b835e8407045454641ff83fe080c02e4217896612ec28841e989ae1442042c08503d2148c25b828d0afe07242c8837283d307a41a58217010a0a6c6df8d1509fa0d9c1b687bd05950db62b1830b09c2) (ReplayFast.packedGroup 6 0x7a43cb40fd882a104c07e810310c1046e00b828d009e046c68a81f5050a052a0f4c57309b9052e18d84150826218415584ab0c320bc443a4147882a104c43082ab0f9d046e42b80b583ea005a037c295051a043a027c1fd002f005c67980170aca01bc0a3804f02960a64386872505960a2c08d81a10ada02d40f486bd038634a4360825683d3141c63881e905da10a43ca41e987d2374a0d0c1a10b2e198a0d0c7a10f45005e0378147009e052c14c82cb0516084c08d8415082621842b6819d04aa21842b1870d016a070c109819d019621842b186bd00d2005c17684290cf9005e31183b31c9a130c107830f0062005a0cec5bb0cb21644376414b8236051c027806f021e217414980a909e6370c2ab814b190615fc15a86d70e7a212c2db87110ab236fc41e414b8082043c04d80a919c21054430881d0956185c39e81a110f5046e0a3804f00de046c0a5810f05961c34145819d0aca09446518df307e61464208804d016a070e1a882cc833b051c027819d0297338442e80f9010e394c12b41479aca013a08dc4ed09de105203fc6eb1c2a0c1429b404f80de01fc0278147038607a40a5811b01520a3c64182b504b108462ad855d020a289a0a5c07f00de013c0a381c303d209d402084150826052c054809b051e084415a861701fa187a108c73d0342212c419855b15e6041450d41a18e7a13f42dd806903d6130c0d080cb06a5052e209841500fe01bc0278147038607a413a82a5034e0b2c2b6814b013e08c20f4c2a7053e1d4c05481e90c2e12ac4308283048d07a639e884b0b6e156c38841c3809e01fc0e1827509aa0e142088c710829070e0a3804f00fe01bc153829f05a602a4043857b03d1051e108804e810f02a428982170136014c02a841508260e1436184d30655013e03f806f010e051c0e18ce118ce37fc11d804f07360b541478c83094a096216ac39b0ea6190425584a70e7a212c2db855d1079013e11d81c3028e021c03f806f1ca613b41698275051e013c0268c831cd60d4473642d38bbe190211dc1c318ce33840a3808700de08ec169828f1906129412c880506a21ae2169c361028d096639e878c848f137439b88370a0e168211dc147050a09420f9c2650da1070e08d8147810e01fc03784150476338463385d11bfe091c12c814707360fbc43a8cd1094e1cf20a3c06f00fe1054123856318ce338420984e10616070c1a78349013a051c1b28571064211bc253867d0ce606dc0f941c3882a091c2708563082619f433981c3094a30c424081dd01f9070e39e81c2855713842b984ab0a32147c1e583490556392212cc06f00fe021c20a823b1bfe091c2e8841309aa127c656835106921f0c14782590a3e32aa12cc24709aa0b541e5855706e5091e13a84dd10c232b41f986d28477104c20a808700fe01bc15382a5034e0b2c13a856d02960d440ce8231882619f433982310ad60bb2118c55d03e7212c2c88852833b105403785b50595052e2b1870d0e4a069c24f86bd0bc2141c065884b0ab6157435f82ed060e30ec0a5848119d21292043ce65054a0a1404340d5848e245a043ce6500fe0a9c13a831b00de1054209886b1a2a0b5406a819d19a2205c24e8875010e140c1a886570e150676037807f1cca0a9c06a83ef08260c6c435841504ea345416a84e1061602fc62080150026016402b84a502ae3154160833306a21ff43b081390d96140c38540d588260c6c435841500fe399415382751a2a135424f8cad06920f2c28c8caa80ff01bc118819d063e0fcc03f82590596387c56580a9013610ac3a4850719c6212c369855b051e320c15a86ba80ff01bc118831f07e606740f982cb1c3e2b2c6708c671bfe01fc1cd874905a6141c2528ce319060a3c369407f8596050406a8e1f159606042e88c67035213fc21584d909da1bac6fa83930fce01fc1a48029100e0e9411d860315e90c7e0ce806f0462139418f83350a0a02a414783f10aa1168631b8712866b139415386dd01520cd218fc25909ca06740378231063e141463385d1051e09441f88551100a0d4442f45519c6234bc68f84108a0b01bc12c8231066f0fc4165431f89ca08c436b86dd07e22b2c3698337063e0ec442d850319c509660f9821180a231020f9c19d1cca046a0cec06f046206a420a841306760e9c0ce821107e60b2c70f8acb18ce2184324818109b232d4277876d0ba232fc1a8834900fe201c0f985c30bae096457a83a5863e0a3c352431f838a0e940e5421180de0844118c2730c7a20720cec415033a09cc1188cb510c108c620a819d04e60c6c732821107e621842778727197d08464418414833b361c153406f80de159411882111b760c7c13a819d05320a2c64185a109e602947298e5b0196154415a857f096e0b3405a8db70ada14122d0c31f033a0a2c108806f0bd233640078dc68a0b3a04282864487b330cc16c419d84220c7c6dd806f033a338414786b8863f0844118806f06c217242b282a30fee0a0c2bd84f319b201dc18f851d0f2e311426e421180de0f64234821087b30f642d08299046201bc2b283f10e5a34b410845a187b201bc2b2819d0142168414785d11a5a217a1ecc3d90b461726050885c8b4708c4290c3f10fed0f660378361850a0a7a169c3d90eea212a118cd65046109466f98842846309440cec06f0237)) (q (ReplayFast.packedGroup 6 0x52201dc52d0a460f2425b857d039214bc22a8457016e00ec0bd82dd089e05943ec87da80d701ac108407f8c9e000c158845308aa25b40c28977091a1f12035c1ef063607bc035824d0836000c00f8523096e14bc2948453095e115422c851d0072036412881bb014601fc1208eab03d203d42858d7102f2167462080bf10ae016400681a900e6054c18983a7055a170434983e302ce09a449440f589920164620407f80d6094425b84af00fe142c22984590376000c1588523096e1154148857f0392206c36486930e861ab203fc06b03de094405180f508a612dc22a849d00fe05ca128c4c1095e05246c281c71b76099a123c45308aa1f220f7c1db00d7084425b84c100d6359418d81490e0a0904755828d03dd052625b8453095e1154288849d06d21aba035c3f5098214bc03581bd054901ae1898247049a106c00182b1096e114c25784550a2212741b4884b1ae20524035848500f200fc01686a11b02252201fc45508a612dc2578511093a0da41288003003e00fc2f383770c6501ae296852f016e01aa157c04300820502104c44f04110aae21f8dfe830b000c494845d12ed05e6155818502f224ea155c96702ee2522072cd37191d037e06f80e511a90a9613a828d04c100be01781d50e5108ee0e6800308a608ea0a4c0030562148c296852908a614740c88148850710b44b7401d803a241c047888e84a3007448a8097120d054e001801f194a16741ed85b3126225140a989a88413000c229865b0cde0acc3434085810a000a06cc0d90411039e07386f3122d00be0178029117d093600182e905d62672123cdaf0f95090e48e80ff11cd08ee481890b111e06bc4904231849a33ec0b14215916203fc45640e781d2039c4844213923a0404454421180060ac425f84af1b89059e2d985a702cd083e49a8579125505960b284071191082648b80dd11d507a6016802b11dd076e3cb8d99020e233a0e9c8a5020a238a0e8c04700820e6a0e1c01f0b3d06fe239868882df0174168816e836f058c2884195808e011472e41839aae0dca0a7c4ed0129021e4ed8101162d01f608089f680d3074c3a640258e6a289200bc07d00d200941378016804b005c62e8861002e00942b38d2d029d0096012807d8a5e005c260827d04c1009600b8c5900fa005c1378861004a01f662e801680e30bbc30a4025804a01a662c8016804b005c0ca81830536009407980bd1c0208540e14025882a060c14d8025010e1742012c4ef03060a6c00b826f032a0a6463d826d0ace01a427a81a300fa32646da835106b209841178dff00e2144c10485310d6e134c24182af056206dc381849b092200942c582790ed100964398025110d06de0db81250c7d06de42084650b0e1d6412487208307005c1378195036e06fc14b8182838721a413041bf832a32220dbc017059607f41528c1703430854682419584fa005a0c1c5b1082904466c5888f12160444467414f89ea005a0a5c4d909da389c0528d76828f140c2d2411b81fa15745e740fd8ab615645e440ef9c2a144c2758dbc819715642ae8bd4816b21945c240958a261c24288408585c20bac4ca4071810a20cc03881da810b28540828aec80e31574121406f9b7e37fa031c5110a26013e27584a2802f005c027829d052e018c6b2810e80c7005c0278195052e0a74051806300de02d403b85210b7a3112037c0f519e6095a031c0170146013c14b829d082a02d42f48077001a305c3fb832d0a42158c622851d09fa0252027c017009e01bc07e807118ce0a6c0538dff00c61d4c0428c830c1a33cc065853d0a3206842558c450c3237e443c80ef108208440db40ef8b321c54299836f085220aa065c071002e029c2e8808500de013c0318dff053606842558cfd09c6146428f87c30afe39641e58c2d067102160318071002e029c6ff85d1053603f402784150826021443084ab055618641788766810b005c038829b00c6029c6ff85d1009e051a031c01700e2029c670806f00c6159464185091a5a02d42f48cd9001e13ec3e981ee80c701c400b80a71bfe174414d804f082a02142f48cd900ee018c27e88610ac63114270851d098902162098415037e21842bb8cfd10c60d5c1b2407181fa01bc027801700e2069c065811b010a052c17683b91b8603ba0a5cc8305961574420884b08521af46fb86bf02960c8466287b707a231c43c2414b8722176c2078cf301a1021603782a1019603f40388213034e013c679887902960bb4042818282971574420842d13aa08a439f411b81fa01c419b40cb81fa01bc03882130e1a0b2c0d382a1009e005c20a841310c206742b1856d0ade18a4065811b077e083c29f81d10461046e109819d034e08f40ea823080e3005c027806f054203f408d8071001a052c6388cf301a5052e150807100be0b3208dc7bd037a09d42708563082a104c08d811f09fa383a08dc1bd00e2017c0b182cd077219f4339814e81fb005c07e8103814e399207ec06f009e03f468a831b0f0e3a040e1870e81fb0c6c07e806f054202d413a8563002e15bc29e8c710a4610441aa82cc81fb01bc18d84151a2a03f43c381c31d0103f6209841500de0a8405a8275002e15bc1f7831b1a2a158c18587fd0f320ca2037c04f002e0a54146811b00de1fdc05180b500ee36ec0b1832d01fa15942bd80950a3a) (ReplayFast.packedGroup 6 0x269401780030a46238c01d83a300d60c544cf843b070231b44d58df1014901fe017839f003e00ea03cc01d00060ac40428079065e01fa042c45508a612740178443060e118203fc45508a6127400f802f1b0e00740e9407988aa114c24e802f003a148c21d8381056e31b44d58df100f2100200fc01d005e0e7c4718107003a02644628029134a00bc1cf88e301c6000c68681a905d613fc00f89710f7a07044a981430c3624ca03dcce91d2900b600e8947005a254c0e1800280f300744d2855d12c500d61738195006e00d4019801d08aa26bc4a389970e4606fa035c45308aa1ed201fc01d13561154229849d135e2694291852d078a265c1d4848680771154229849d003a000c4d289af11c60e8c035403988aa114c24e801d014626ba017c01d005e0c6c48c811311f900be396801d803a010402180391bb600ec017801d05ce00e401b8033086a0fb4104402f805e00ee01c82af003900be01c801d008e148c25b8441086a15f4230865d005d00e61b3801c805f0b9c0ca80370066114c22a868b0d461a9c17985c0803b00bc01f801d0206021403c807b005e00fc01d801d098212bc28e857301ce00e403f8d711082027407280d480ff12bc28e857301ce02ac6c286e3013a0bdc03f4085805e0a5c03c807b0076007429184b70afa35c40e488410b2207f4425407980f600bc01f803b003a12bc28e82c31d260bec03c857300fe040c212407f8a4614b41e284b70afa07244208dc1089e161c4184079897e00bc161803b096e3a4c17d835d0a4601ec29683c50afa072400e829b052e10944208609010900be257851d01b215cc03c802f00f600ec00e8523096e12bc2be850d03920a642684079807e00bc00e8e8f1cc900be017807b00f200fc01d801d0a4612dc257857d0a1a072418d80c9015a113c2d588410b1a20ba017c07b00f200ec00e84b7095e143c212818f124200bc00e84af096e01e4287803b00f610940c785230afa05240e4828b00fd01ee01f803b003a148c29683e11a560be418d83ce80f3036403d803b0a461154229849d18da00fc01d801d0a46032403c407b88aa114c24e8cfb096e12bc0db40798c42084a01fc03f095e14742b9807b053601e201fc07900f600ec00e8523096e0a7468d857d0536204c381803e80f712bc28e807b0ae602da03dc079007600740018523096e114c2578459016e33ec2be81c900f61434147815d041e01fc22e86d4816f00ec00e80b700f701e400e807b01af3384742407981be044406b803b01be0a3425b85230afa01e40e440e7896e12bc07340df81be076a073c50b01a9037e00e803b01ae06f40b18dbb02f618cc1218523096e15f421187dc81af00ec00e8523096e12bc28e857d01ae037c2b980e708a6115424e8e97192102de25784b70a1a02da073c50d10c1037e00e803b01ae12dc291857d0392036467d826f02c6042c06f858f0941037e1ff884081b300741f840d7896e114c25784550a2212741b4845901aa33ec229815d08aa12dc291857d10ee212c24e81c90daa163c1798d03126d035625b80b78a4615f4430409d8006114c0e6823b050610b44d488a3035e24c201fcd1b10261ac201dc01d002d00e600e8230805f367c6d1818e803b106c01d8441087a10cc00e82c3015600fc01c838d04021b8c1038c8f01ce35c4075802e807300ec257851d007215cc00e82c3096e148c219857d039210f405b4039807e00ec00e82c3086610f4220841b03720a5c0738d71063600be1618003003e115401c809d048202b4755802f089e329441d8e3d1a2d02962ac8400803b00ec25784b7007e0074286838d1cba015c6204085934e15744b2401d888210f421980a5003a1154229849d0a46106c001801f056214746b2831b01ce35c40648175015a02146bf844f07b6035205bc3f506f237c42dc40a59b42017c18d82da807f00ec220870d064e02941548076807700ec68a803e8147206c349407f936215e44c2403f807e00ec21f870c80f3042c2bc8610807f00ec68a803b007e10fc0ed403f80763454260852f007e1ef40de828d07da1c7a01fc03b0862148c25b82cf039212bc2ec807b06d2028c05b8dbb02f610fc20d800308a600fc1f6807f0f5900fe1b480b71b76000c1588d9b08a60fd418980d7186a056403c8d8d01be00fa06bc0030562114c22a881b0d921a4c3f286ac816f114c22a8cfb0382206c3498d670e5d028e25b84c105163a6c01d852304da33ec03d8369096e12bc2ec82cf10d901fe31982430682085203dc4b708a612bc22a80d680d7114c22a87b7048d00ee257851d007601ac051857280d700ec1f6806b1aca052467d8453188201647498d710dbd01ae01d870d07da33ec7128149095e14742b98cfb00ea01dc71284b7051601ea01dc06b086a00ec05184c10a5e097c05b807f052a137425b85230afa03d40e4407f896e148c2be81c908a612bc22a8511029212746c282930d2e0da403f820f103606ac37240b781461f3201dc03b0636130405b852f0076097c296806b01da12dc29184350afa0724257845508b2115c06c8dc91b7600340bd80cf078a0b6443f805b0a16055c26e8453030a1b2207ac9750af225a206cc4b70a4615f40e480d91c2a0a5415f84ce807701ac21a80b7007605840fa80d9898212bc6c78148816f01ac051c2990536))) (q (q (ReplayFast.packedGroup 6 0x145a0a4c0d90ef1050e43481210979036606c8c5d1005036662c826f0fe62002003c00701b1048600382b6823f001c0b74117800e1262073c00703fd0376003837c80bb001c2314047800e105a002c0070009011600385848087001c38e4041800e0e2a01fc007071d00f60038c368073001c0e74037800e31d2019c0070a9500c600381fa8017001c103400980ba001e00380170011001e01c8153001200c401b803306fe10c402080070016011c1f68073057a1144176803f0ce100e601b803100661d7201bc009086a10ec01b803100660a14352403788a2001c0208143001600c40198045008e054c6688dfd00720b0425385e9061a00dc65986a50e921a8c14a877a8073050c33b867f0b1a19ea01bc1430cbe19942c68660801300240218041006200cc0a082da8013001c020803701ba00f403980390696010c004803100660b6c22080bd0c5500e601b8033023e0f1c341803701ba039c1a5811f006600e422087d718060ebc5a74039823e00dc018803300721c1c1d483ab02422902073c0dd006e00cc08f83c70286045c073840507f61a6a073c68507fe1a3a06ec0370066047c1e381430086010402380dd02820e640738149085e1a120a4c40307f619aa073c041008e050c06e83990086050401b8033023e0f1c0a481390d0a039c33540dd806200cc16d814b006200cc316804102ae052c003815500e6047c01b803100660a3c06e810913be048c4dd40e7823e00dc01880331516039c1d681231505055e0a58047028601040aa8395006e00cc08f83c70062196c333868b01ce0dac0918a86829700dc019811f078e32f40a541558ca216a46318153828619740aa86b2823f32f401b811f0082010c019803105b6050401e843f02a6062434c4153806600c41db411f80860104003807302a60504221843f197a00c401b835f08a218ac0c4811e82ab050c40d865d0d55054e018803305b5047e08f866c829706cc33684030d1d052601b803316f62c6c5c383171939050e01884f50ca104ee2c7813081fb036c07e411f867a301a08ec40710a9046e3f687f4822f00c401b834b09f2074203dc43500f5044609681271661043627e85be8217026c732406780ce0202042c2db06360212058c0b1077a3392081c017197903f60bb822b069903d60e286d70dba137a077c3050c4d03ae0cc853881cf0d1452440d9827e04f402e40d5811e1132058c0b118a103160098448816f004c22340a3802e0a22043ccc307da0e243a585430916388c28984eb1ba20c0400884a300a617a2042c085156604ac51740858232045451a407b8862004a01ec4fd198100d601a8b3902262daa016c5690145008e42784051045008603d81ec802b145405b8347190d004e0478013002a00842b183ed09aa008c3bc86070f06394c68486fb0bd61cec366878f0176150412482651c720212011c4ed01aa3942010c3ed0ede0fb43c687790f1e00840aa82891ad600f43bb83f90f161e0c184828080431bec05d878f0a6a1cec2f5824900461ddc184836b005a1b3467e85430f120acc010402d84ca088c18c40238e7610340ec802d0f06036406283d3010d0086247810c802b023c13f8013811e039c00a83ed00461de426a83ed0ede1b3437d806d017606c43c484ab0a8611b401080128047135467e820104e6150c153856108be2084274800f1b421ccc077401581ce023c13780228027005400980bf01d5005670c801501d7274408c89bc81cf023c06f80e58f2620443c640df84de316206ec7f1104a209a06ccdc118be01fa03dc40700f5032e0f180ca81af206c40440038006216206ac0030295034e001824481a3000c71340678006019a065c00303bd032600186388173000c11740b78006384a058c0031a7502b60018d2c8157000c05840a5800617da04ec0031899023e04783f50f2212a43c785930f19023e62e80a507ea0274052808f07e9029642a8809014712a41fa409d90a21634254884c811f16242c384a9109501661368c58802b02fc620801500b20af2042c3d3073a02e4176407f85da15740d3407b880a1f4203cc0cb0f7e2fea035c0fd02362fca01fc67507461d8a01dc5930b12214a01cc03914a6048408e8a4480732d445c34035823217d200fc01f0bd900be017812d005e045c0948a56805f00bc08c819e805f045c5b8402d81320b6c0688e3b01a5007e08c8694803b03742e340038006011c021801f07d6007200fc003032a00e400ec0350007007400f89af000600fc01784b7095e047c016850b0a1a0c0c1028546805b114c22a813a803f00fc03d8003807e00bc00f802d1b0e00744d2800311c60e8c01d89af05620b7c25b845308b2308c0dd85591d22203a016c0030562007419780d7005d007e017801f1b0e007403588a5134a000c47183a3007626bc01685590b3501ae01d802f1a1a00b625b86ea803f007401f802f1d1e007c73288e2803f007400f88a508aa114c24e84ff0006269417580e300d60c544cf82c31d0a184c4a98171011e00b2035c01d134a000c1d18e8f005e148c29687b307aa005c300401f88aa114c00f849c807f00bc00e8003056212fc257845508ae01e44d7803900d60cbc63b843b07120f6401f4039805e007429184b7095e10e4221857d023e142c01c81c880d7007403f88a500d6361c017406b803a) (ReplayFast.packedGroup 6 0xfdc3bf407793da381c654850716fd013e1898cd109aa013c4f6803119a20c4c26a804f13da361c4e78e5f014e02d41378299140a01dc10e814b13e901de37c82b30dfd013e7038e2500ee3944289805500a6013a061c0df19a21b3c38083830f3502d65ba8d0d1439029e69e82c50a2501e613a804680d300043f3404b8c0e0552024c43d02c1011e14f82a1006307f414a829b0062011c0248cf300d2005c2c14049808e00c402480310536218425580a7053a0a540a08dff1cca03b471985e302a608f42b98c451a0231240ea85db0262005c606804b0c861c52025c5990b6e01aa024c0490eca1d52024c64701e1011e02380f30195011e023829b052a38ba023c1fd00620a54633804700921834641886080930a6c2558e08808f029c018814101da37fc0fa804905360a7414a8079009612ac14d829d052a1c5426e8047018e1ad2025c6190095012606d822505360a7414a8049016a03dc59640b5818604bc35a81d514cd012606d80b504f203f410f81f5044a0a6c14e80490956020c0668d0b0c321a44116812f171a075452d40fd84f20a6c0fe8031020203f43908cdd0df904063988cdd0e0103f62cc871481b702d4018829b03fa036c10d80fd19ba09e4041815c81fb02d406d821b03fa00c438a86fd0b321c0206dc2250536036c07bcd0b18b2033206dc29b04520a7414a86b503aa04a451d40cd806207f4638819c816b02d407680cb8062183a063c1f5030d02d605a8295053a2b4401880a71bfe2bb42ae80171082107c57840b5852a0a7414d80b5011a00c405380c7153201246ff84ab153e31242ae8a9504321c52063c29d006208a400b813315b502d65678adf04522a6a046c7b9011a2b0c1158a9c811b08a41138a9680971c54023c64b0bc901162c1807b1c2100de67187ab103616343d3401d8f2600743c8403183ea07f414a8045006e00c403d80df0b6e32ec023858d0f2500c60188037027a0a6c0228c4103ea131c686829d052a309c3a980470aba0092023c1f30e2900c609e829b008a31040fa84c71a1a00c4053829507ba0aac21c8e110aee12b42598e7d004218aa01bc13d0536011462081f5098e34340fc84ab02be00c4053829d052a00dc1ee82ab0872011c7088c270aee012c25684b30ebe39f40104037853604f40228c4103ea131c68681f90956057c0fe80a7053a0a540468e11184e012c035803717c21e042c6877c80971c54025859b0da21dcc0d8879c811b0a6c09e8045188207e40fa84ab02be07f414e829500f632ec046806b0e2a0f0c2e785790bc902360538539093a306403e8d0b0bde154c1d083c4808b361c02480a7027a011401b804703ea07f414d8295011a32f403d8be102910236046809397c202462678818811b01ec046812d02561d5c6dd8a6a811b2f7c3e081291b7629d203ec111167204945ef404983ea07f414d84dd19ba1b14135858d0b121c5413286e8808b04f462081f503fa07e4018829b014e0a7414a8c5909ba01f46868dc91b760e1c046800f1c160114035884b0e2a14cc2808048808b0f7421c8e1d19760114010862c811b316426e813d188200346e4807d8eae1b4c03d812d0f8100ae00088c70056045448d402b8ac6159c3c888c7005601f409589ac8057159c2b2802b0f2501f62b185670f2215943c984b9096201f4094897e80fb0a5461e881a8057162c3c340018002026405684691a3a159c2b287930f22398c00ec5890f19006628385ba8003024c0bd868d0516000400b817b01660c6c3a3400182f638a4059801902fa05ec04981d7102e060404680b3063605e406d809f01020784008807d045600ac05a800102020b5c6f683a708e2031c2d681688003007469280010b5d00ae059809f0cd2020200cc17b01660c6c00c84090e8d00660bd818500320d64225401982f6032c71480b309ae0c6c0bc80db030a1e7c19d802b0836040417180fd075a02d407b81131c521a344f6801901220d6c1b880cd0c9903de07b84b5095a0bfc36d848881fb0b8c0bd80b3063605e4049811313da1a0404880fd03c201f20c2c0b302f60c6c1a8874682032de40808a1e82fb345422640cb82f6135c04980cb02f6113468a80b282f7361c05940cd82fa06040bd8cd3102d024e0598093142e04046c38b6e80fb01f45ac4093819a024c059417b96ae04044fa417993ba040458c40938636024a084ca2502122fba0a8c3070c4d033605980cd02a2049459789dd0532042459b4151817a026c73281790f2639ec0a8808082f315e4092869f0f1e10e42ae8b4e817b03cc0d080bc819b0c6c059c2cb0136061414c828f1c3e12ec092817901da05040c48225044e0334685817b001a02cc2108e5503ba1024130862b0af21e4a0c4c2cb0136061414d8acb0532387c14784bb024a05e407681410302063c012855d01d2093c2e985c503e21d2421d8188831f0b2c04d8185051e12ec092817901da050421c8189825a18aa0c2c6d30e8a04244e7417b93ee04145624179954204144ee4177846e11e20bac467064505ce2208e00806f065c01b417195e20494551416f953a04144ec41678256049c51e416583020f6a0b1c07b197905862208012813b0c742aa8e170a9a31947198815013a033a0aec5d50e410566722853a82af34546c3801282ab153c00b8c6c82a71464667414b9a7e)) (q (ReplayFast.packedGroup 6 0x1046d5825504a6002c01f80d4801713c41ef83dd076a10dc0058c190a2217e428940518082009c426404f863601041e083b9011e0e9c20d8001101601845408a331512006c07f810701c60b940278a7308762a140188a630532025c0288a6880c3010403183c10772023c1d3806108760b2c0a48175022a0b1a030c0011016106c226803100c2300c57c8c011772006c08380e30686022c2838be505322f5c0c086ee80c30cfc0308c0880c7010420584090fc21f8c2c387de80c32bf45dd82e50112006c08380e317d60a645ec80518aba0592025c4eb0012125c05f40418082012a022c5110bb20582021c1571b0e05f2020c0410086037c3c4804501be1b340fe808700a20522029c15702f901463b781b10df5010673b8067008637f4031815700f6343c1398041021e00c40fb81c503260962020c14908d2010401880270e2602ec042404188d209cc67e804109c6158c028807301a2003c6fd823909d2357402d82a71bae01ac030878c80a3014c02880a1054e0a8c12b823305b5018e2718067008633f470a82730402158436b85130472064c007873300c5019e02480df00da1dbc1c48045804e1e32021c04501be1e3466884db0085017608e87e08077144c17d847b031a11dc04a4027804e1e3c62e8027008200ec2c488508077009c020803b110d009e02e858d004e164c42a405d8b1a009c2c98c5d0f2100963158025083a1d2202bc1270256291a027c00114a901361f8804b808204ec0134045808216340134043809217ca013c0830f26040c013816300d9009e0418043008a009c08183ed19a21e22013c0410ee21bdc2558cd104c6012c10587390492052423a85cd0be2009c63887ba8097028c03d8288808b020c3c9404381061e4c3b7845b0082010c41f81310b321e32021c1fd09da013426a850d060a012c0208563180a0f8400b8cd710520f942518dbd04e60a3c02b80d3188201fa020c0df0f1d00e60f2865301de0ae2002c0f9000900de17783db08060dd200ec12d02cd006652f850714dd001600280a10b920114020812100ba006402f8099064a023c3784019803a0014050804100ba010c00c8039008a00f414c82930f8e172401881b5009e31240a284930fa607ac25c8077006e023c049404f852600c40f24041808a00140218019007a0a6414985c90062010400e809d053202842e482930f8e019c0da804f030e312406080c30496152411a8091019601f4395817f011e10e45f0869d05ea051c3a040c3815a026428d82ba809f079470281e6808b010c00c82990956011200ec031000a010c00c82930532172405087c7009e0074149809d8aca02b435c40679aca338c030c1070ca9010601e80a10f8e00c40b9804105fa10ec686809900c201cc6fe800f00ce355c0e340679aa614642c0801c808700142e482990062010c289847d007e34340c88560808700142e480310286028414c82930332048408b805d01d6085c02184351a9a34746424045800a17240508299098e013c37a8072808702843788043001e34340ad8560800b0a641498031008a00146b2806701ba050c12e84dd0da605cc71a851280cf006402282568033094c029819119c20064027c2990062158c00284c71a1a21c4039401980a60a64149804f0f8e0062027c257033213cc14c82930062172c0278067018e0062027ce2f09b9001602282990062207c12b84f319c2062c0cc85cb098e310404e8005009e1cf406f85b6809f12ac0b98395184a15d4027851908fd00160028e5e813b00c43698067000b05cc002404585320a4c01885e30186027407880f5008a03cc1498299008a094c40e84ab02be217400b86171aca1d5c6a487c10e7a15e43734045808a028a07accf3013a0a6406185e310c203ce09f80f281e30a64061817301ed0276129809d007e380204ec031013a0a4c15c40c3813a0a642f182930185037614c86d70762048470a40c3806203c46ab81e509ba15dc0b684ab02e6361c15c80fd0b6d027614c85e304a60a4c018809b028233cc07a80f109ba12ac2638c41013a39540d284f7009e00fc061404f89ba00c409b85b7093a1cf442d8173009e123204ec4dd0ac6037424f85b7013a03f624e873c81eb03f414c85e301e903f614c8253013605041498031007e21a407e843518d608d403e40fd853203de6b286d281eb026c079cd650532050414980310da61cdc3ab8173086a20dc3e085070af21e92033c6d30e6e0aac41e81470e21006614c82930062014c0c88ce10316066412981e50ff6182c2ee8dbb01e600642b28cbb09f6103403340f3806213742db85771b0e05cc39e40199b7600040188173086a006418d807c80331cdc3ab8019106d03c60cd81cb096203d2073cba31732087c5e540db97b6189442540cd808e0a4c689404784fa011a065c11b10361fba063cc17015e096a021ce230085030e26a8c6e817f039c1d840ab8b0e1c52053c13d027e00c408b851280ef05dc0558c1680eb345403a8449089a02fc0068ddd1b0e01da036cdfd00d901d60988017084d01b60278139026e0c4c098800106fe0c6c1388e0700ea112c3d7844c809f013c03680a6816b10ec00b40a781be1b3203bc31b06fd013e1898cd1009e030c03b8d0d006227f42818507145628840908a051c6638042218a2501be15743668c410e2a) (q (ReplayFast.packedGroup 6 0x2413b800d18ba001c6148dbb00f61064165835100a500360048c7b034609dc00682608017005c003400998f6001c13b8059099a068c0188c5d0ace005c05a808700f604f409f84fd021a02e4110800b06222564313805f0926013c004400d879a0b32005c7750085002603480670011001e002800704fa002c0068014801709f4003800f025a049c00580ad001a02f40b7400f80460014007800d000d003e011800b002a02b40088007020a1a7c0b88031001d00464ef81251431003663d81a30019002e2b38004800f006c00584b906c612c401980070039002e002800b04fa00ba005c00b00220072005c005015a007400580490595002e010801d001602dc1dd827d0031002e01080ad003e00746318033059611ac00587d5006a004a010c00503460084011c27d0009008600f803d04c10076012804d0037000403240198996341200ac01d0c59003665c85ee800b01540268004800f009c0224005800a022c003802b015a0192003c005001a0b2c0038005001a043c03682cb08d601341658049004e01bc0418013805a0102003c07b000d0036002800d00e9004668a80c4801b00140094007800a01341654005806200440958085002a00440068007000a299c52f8181024e28ec18d80ed146205cc00d80e1020a1ea400c8a6f136e108c05085ff055629b4538803b0aba20e401b401580220034003806d051e00c400e80ed02e604ac0108015025a2982010c12d14f10056283806a80230034003808b000a02140088a75179a00a40918b39063603b43e08ae7006205cc050801b01c22ed43d48bed055605040c0850717e2008c03f855d05de120c3ce871500fa056430a4011801a001c045800500da0a3c0d48031004218b418d80ed02e600440948cb114ca2a1c05085070071004653f875b17a62edc5fc8af10d5200a42fd81810112006c038400d801a159401f400d802200c4013800701160214056800d001e1f02008c027000e00c400884b109721594022804700c601741fe40118062009c003809b0556022c0028085015a003400783d7107a1d4c39b841f0aba03a40c088410e2a110403c804300fe20dc03b8097006e34fc0d68630801b01b41478014800f000404580070116023c04684450152361c02b80ed004e016c0308051010201cc6868011001a012c0678c471bdd015e0458056811f022c012808b0a4a14ac28f805701921b6401f408181160214369862b051e0202046c08b0049001e00380248117005c02ac055007d021e20a8003083102163fc8084806b023c01a404b809600d201dc03b006901160228034807300e401a40838c3a00d203fc0a7006900b60168034802b005401a407990d200d203bc82d006901be38d803480d7321c01a4069892e00d2033c495006901861c4803480bb0dec01a405b870200d2028c38d0069013e27f8066808f144401a40438a2600d201ec20d079900d642580350b2a01da01ac05d00aa04c2019c28503fa09f40724025806a010c02680330636319c67080ed007a157c62c86d3004a020a021c03501da319c1f54033806605040768035809a000402b4033851e026c050804d00660c6c02b4033809a01a431581350975003e019810b051e02f4007803e806700cc18d8043006a110402388691a7202bc12f8cbd007d011e65e8c5901c9010e019831b021600d2019cd8704c602b43468d8700273454009804c8047144c06d402180de001e21f80070062008401180fb07ce0c1c22187750f19008e010803101f60db41f3402180421b6400380e48043001c303803e800f110c0218007006202442b3813f087e110c00280210a26029c0288023106a0184058805b006601e43a7807e806701e406c806b01760234147804e8043016c043400780420f74003800504f608342ab816b047d0086023828f027e00cc10687eb011600c421c843f08860082019c439087e00c4221808b00660082011c13f01f60c1c313800703260532010c05b0c56008401380230166219a019c047051e024402d8567027e10e42218dc9015a33642668011001a00cc0108d0b087218b2023c005008d024613680cc810304ac0968a7c80af015c1db406580ca29540958b8880cb0464101405b850e003a02ac285001f18ec04880270f1a003c0fe8054801f07f46798cbb190639ec0c18093013e020421d800f034a371c730405599e613ec6418e7b00aa016c03286b8812713ec6418511029e144c0c687fa8123149c715408f8ace1024164406b815601aa03cc793011e09b4370871910a6120c03c80870b2a211409f813d022e0564424408f98b21e4a045c08b027e0e5a045cdff0c0a010a019c35f181a00cc6a2405f864a0cc402f85fc810f009c02ec0d700ed0106020805c810b01043c84083808219e203fc0410ea101f602087a680f3010442a407780822132036c04104e901ae020871680cf0104273406380820fca030c0410a89014607d8150809f039c3f4403f80821e4c3c885870f1d002e02083f48007002c001840b01ad002e020808f001610e4000843b0056145409e8031027e13d401c80a5051e0a4c08488470aba1e3a005c0410015000e02080030017013c047800106fd000e020879100a207f421d82170a2604fc09e827d0006002c266818d023d002e0208051009e155c005843b000a145465080788017) (ReplayFast.packedGroup 1 0x504fa002c000807b000d000600180010d49000e005800318f633ac0048d0b0c690026004800b0007000c00340098016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19378 : (runProg 6 (evenMask 217) (s19378,get4 s19378 0) p19378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h46 h64 h78 h79 h87 h90 h96 h106 h109 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u9 := (R u15 (R u14 (R u13 Z600 13) 14) 15)
  have u29 := (R u15 (R u14 (R u13 Z602 13) 14) 15)
  have u45 := (R u15 (R u14 (R u13 Z603 13) 14) 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19378 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5766 u45 45) u106 106) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1223 96),Z6829,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2418,(R Z7819 u46 46),Z2418,Z2418⟩,Z3763⟩,⟨⟨(R Z329 u79 79),(R Z5869 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z7018 u46 46),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,Z2665,(R (R Z4589 u45 45) u109 109)⟩,⟨⟨(R u14 (R u13 Z654 13) 14),Z6226,(R u14 (R u13 Z654 13) 14),(R u14 (R u13 Z654 13) 14)⟩,⟨(R u68 Z1860 68),(R Z7163 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u64 Z2876 64),(R (R Z5336 u29 29) u90 90)⟩,⟨⟨(R u4 Z987 4),Z6590,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2064,Z7476,Z2064,Z2064⟩,(R Z3260 u128 128),(R (R Z5550 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5789 u45 45) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1310,(R Z6870 u46 46),Z1310,Z1310⟩,Z2461,Z3877⟩,⟨⟨(R u68 Z371 68),Z6006,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z7049 u46 46),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2715,Z4679⟩,⟨⟨(R u15 Z714 15),Z6342,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1961,Z7205,Z1961,Z1961⟩,(R u121 Z2934 121),(R Z5402 u90 90)⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z6662,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u121 Z2125 121),Z7526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R (R Z5581 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5820 u45 45) u109 109) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1390,Z6910,Z1390,Z1390⟩,Z2495,(R Z4298 u90 90)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z6078,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1762 u106 106),Z7096,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2748 117),(R (R Z5074 u29 29) u90 90)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6422,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1986,Z7262,Z1986,Z1986⟩,(R u57 Z2956 57),(R Z5430 u29 29)⟩,⟨⟨Z1119,Z6737,Z1119,Z1119⟩,⟨Z2233,Z7685,Z2233,Z2233⟩,Z3546,(R (R (R Z5684 u45 45) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5848,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1499 u77 77),Z6973,(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2582,(R Z4504 u124 124)⟩,⟨⟨(R u4 Z560 4),Z6150,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1822 4),Z7131,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2787 117),(R (R Z5171 u45 45) u109 109)⟩,⟨⟨Z917,Z6514,Z917,Z917⟩,⟨Z2026,Z7432,Z2026,Z2026⟩,(R u57 (R u53 Z3110 53) 57),(R Z5500 u124 124)⟩,⟨⟨(R u87 Z1172 87),Z6781,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7744 u46 46),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3644,(R (R Z5730 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5773 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,Z6842,Z1235,Z1235⟩,⟨Z2432,(R Z7833 u46 46),Z2432,Z2432⟩,Z3783⟩,⟨⟨(R u4 Z340 4),Z5954,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1597 87),(R Z7027 u46 46),(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2669,Z4604⟩,⟨⟨(R u14 (R u13 Z660 13) 14),Z6306,(R u14 (R u13 Z660 13) 14),(R u14 (R u13 Z660 13) 14)⟩,⟨(R u53 Z1874 53),(R Z7168 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2904,(R (R Z5376 u90 90) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6606,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2070,(R Z7483 u46 46),Z2070,Z2070⟩,(R u64 Z3266 64),(R (R (R Z5560 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5795 u45 45) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1347,(R Z6878 u46 46),Z1347,Z1347⟩,(R u64 Z2471 64),(R Z4134 u29 29)⟩,⟨⟨(R u68 Z378 68),Z6018,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u1 Z1663 1),Z7072,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2722 53),Z4714⟩,⟨⟨(R u15 (R u13 Z719 13) 15),Z6362,(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨Z1966,Z7235,Z1966,Z1966⟩,(R u121 Z2939 121),(R Z5408 u90 90)⟩,⟨⟨Z1076,Z6682,Z1076,Z1076⟩,⟨Z2194,Z7567,Z2194,Z2194⟩,Z3422,(R (R Z5585 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5827 u45 45) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1398,Z6914,Z1398,Z1398⟩,(R Z2503 u128 128),Z4366⟩,⟨⟨Z523,Z6090,Z523,Z523⟩,⟨Z1782,Z7112,Z1782,Z1782⟩,(R u53 Z2758 53),Z5101⟩,⟨⟨(R u65 Z845 65),Z6442,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2008,(R Z7279 u46 46),Z2008,Z2008⟩,(R u57 Z3003 57),(R Z5478 u124 124)⟩,⟨⟨Z1125,Z6741,Z1125,Z1125⟩,⟨Z2238,Z7692,Z2238,Z2238⟩,Z3566,Z5698⟩⟩,⟨⟨⟨(R Z225 u77 77),Z5855,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u14 Z1519 14),(R Z6988 u46 46),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2602,(R (R Z4524 u45 45) u109 109)⟩,⟨⟨(R u4 Z566 4),Z6162,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1831 4),Z7135,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2809 53),(R Z5190 u124 124)⟩,⟨⟨(R Z942 u23 23),Z6534,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2030,(R Z7449 u46 46),Z2030,Z2030⟩,Z3158,(R Z5506 u124 124)⟩,⟨⟨(R u87 Z1178 87),Z6787,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2293 u124 124),Z7752,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3674,(R Z5740 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5779 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1277 121),Z6846,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7840,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3830⟩,⟨⟨(R u4 Z347 4),Z5974,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1637 96),Z7034,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2690,(R (R Z4626 u45 45) u109 109)⟩,⟨⟨(R u14 Z669 14),Z6318,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u117 Z1913 117),Z7194,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2909 u128 128),(R (R Z5387 u90 90) u124 124)⟩,⟨⟨(R u68 Z1010 68),Z6622,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2077,Z7510,Z2077,Z2077⟩,(R u64 Z3272 64),(R (R (R Z5564 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5800,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1372,Z6891,Z1372,Z1372⟩,Z2481,(R Z4179 u124 124)⟩,⟨⟨(R u65 Z422 65),Z6042,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R Z7078 u46 46),Z1712,Z1712⟩,(R u117 Z2739 117),Z4719⟩,⟨⟨(R u15 Z723 15),Z6382,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1972,Z7248,Z1972,Z1972⟩,(R u121 Z2944 121),(R Z5414 u90 90)⟩,⟨⟨Z1101,Z6702,Z1101,Z1101⟩,⟨Z2212,Z7588,Z2212,Z2212⟩,Z3430,(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5835 u45 45) u109 109) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1420 u32 32),Z6940,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4392 u29 29) u45 45) u109 109)⟩,⟨⟨(R Z544 u79 79),Z6114,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1799,Z7119,Z1799,Z1799⟩,(R u53 Z2763 53),(R (R Z5112 u29 29) u124 124)⟩,⟨⟨Z885,Z6470,Z885,Z885⟩,⟨Z2012,Z7284,Z2012,Z2012⟩,(R u121 Z3038 121),(R (R Z5486 u45 45) u109 109)⟩,⟨⟨(R u87 Z1158 87),Z6745,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2243,Z7700,Z2243,Z2243⟩,Z3581,(R (R Z5717 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z5860 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1535,Z6996,Z1535,Z1535⟩,Z2613,(R (R (R Z4560 u45 45) u106 106) u109 109)⟩,⟨⟨(R u68 Z581 68),Z6186,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1837 4),Z7142,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 (R u87 Z2836 87) 117),(R (R Z5317 u90 90) u106 106)⟩,⟨⟨Z970,(R Z6554 u46 46),Z970,Z970⟩,⟨Z2052,Z7458,Z2052,Z2052⟩,(R Z3205 u128 128),(R Z5526 u29 29)⟩,⟨⟨(R (R Z1207 u23 23) u32 32),Z6791,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z7760,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3696,(R Z5750 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5785 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1299,Z6853,Z1299,Z1299⟩,(R (R Z2453 u79 79) u109 109),Z3866⟩,⟨⟨(R u68 Z361 68),Z5990,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1644 96),Z7042,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2704,(R (R Z4648 u45 45) u109 109)⟩,⟨⟨(R u15 (R u13 Z709 13) 15),(R Z6334 u46 46),(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨(R Z1948 u46 46),(R Z7198 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2930 121),(R (R (R Z5396 u45 45) u90 90) u109 109)⟩,⟨⟨(R u68 Z1016 68),Z6642,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2081,(R Z7518 u46 46),Z2081,Z2081⟩,(R u64 Z3281 64),(R Z5571 u29 29)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5807,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1377,Z6905,Z1377,Z1377⟩,Z2487,(R (R Z4258 u29 29) u90 90)⟩,⟨⟨Z440,Z6058,Z440,Z440⟩,⟨Z1736,Z7086,Z1736,Z1736⟩,(R u117 Z2743 117),(R Z4726 u124 124)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6402,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1976,Z7254,Z1976,Z1976⟩,(R u57 Z2952 57),(R Z5419 u29 29)⟩,⟨⟨Z1113,(R Z6727 u46 46),Z1113,Z1113⟩,⟨Z2222,(R Z7669 u46 46),Z2222,Z2222⟩,Z3500,(R (R Z5669 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1495,Z6944,Z1495,Z1495⟩,(R u121 (R u117 Z2551 117) 121),(R Z4414 u29 29)⟩,⟨⟨(R u4 Z551 4),Z6134,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1814,(R Z7124 u46 46),Z1814,Z1814⟩,(R u117 Z2783 117),(R (R Z5154 u106 106) u124 124)⟩,⟨⟨Z913,Z6494,Z913,Z913⟩,⟨Z2021,(R Z7419 u46 46),Z2021,Z2021⟩,(R u64 Z3069 64),Z5493⟩,⟨⟨(R u87 Z1165 87),Z6755,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2264,(R Z7719 u46 46),Z2264,Z2264⟩,Z3633,(R Z5722 u124 124)⟩⟩,⟨⟨⟨Z281,Z5864,Z281,Z281⟩,⟨(R u15 Z1572 15),Z7003,(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2648,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u68 Z589 68),Z6210,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1853 68),(R Z7154 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2846 117),(R (R (R Z5330 u29 29) u90 90) u106 106)⟩,⟨⟨(R u4 Z980 4),Z6570,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2058,(R Z7470 u46 46),Z2058,Z2058⟩,(R u64 Z3221 64),(R (R (R (R Z5543 u29 29) u45 45) u106 106) u109 109)⟩,⟨⟨(R u96 (R u87 Z1213 87) 96),Z6819,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2401,Z7788,Z2401,Z2401⟩,Z3719,(R Z5756 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5767 u45 45) u106 106) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1224,Z6830,Z1224,Z1224⟩,⟨(R u15 Z2419 15),(R Z7823 u46 46),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3778⟩,⟨⟨Z334,(R Z5870 u124 124),Z334,Z334⟩,⟨(R u96 Z1586 96),Z7019,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2666,(R (R Z4592 u45 45) u109 109)⟩,⟨⟨(R u14 (R u13 Z655 13) 14),Z6294,(R u14 (R u13 Z655 13) 14),(R u14 (R u13 Z655 13) 14)⟩,⟨(R u68 Z1862 68),Z7164,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u64 Z2877 64),(R (R Z5338 u29 29) u90 90)⟩,⟨⟨(R u4 Z989 4),Z6592,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2065,Z7477,Z2065,Z2065⟩,(R Z3261 u128 128),(R (R (R Z5551 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5792 u45 45) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1311,Z6872,Z1311,Z1311⟩,(R u64 Z2462 64),Z3881⟩,⟨⟨(R u68 Z372 68),Z6010,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7050,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R Z2716 u124 124),Z4680⟩,⟨⟨(R u15 (R u13 Z716 13) 15),Z6350,(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨Z1963,Z7217,Z1963,Z1963⟩,(R u121 Z2936 121),(R Z5403 u90 90)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z6666,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2151,(R Z7527 u46 46),Z2151,Z2151⟩,Z3355,(R Z5582 u29 29)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5821 u45 45) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1391,Z6911,Z1391,Z1391⟩,Z2498,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z493,Z6082,Z493,Z493⟩,⟨(R Z1763 u106 106),Z7098,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2751 117),(R Z5081 u90 90)⟩,⟨⟨(R u1 Z814 1),Z6426,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1995,Z7263,Z1995,Z1995⟩,(R u121 Z2977 121),Z5449⟩,⟨⟨Z1122,Z6738,Z1122,Z1122⟩,⟨Z2234,Z7688,Z2234,Z2234⟩,Z3547,Z5693⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5849,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1500,(R Z6978 u46 46),Z1500,Z1500⟩,Z2585,Z4506⟩,⟨⟨(R u4 Z561 4),(R Z6154 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1825 4),Z7132,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2788 117),Z5174⟩,⟨⟨(R Z938 u23 23),(R Z6518 u46 46),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2027,Z7434,Z2027,Z2027⟩,(R u121 (R u117 Z3136 117) 121),Z5502⟩,⟨⟨(R u87 Z1175 87),Z6782,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2290 u106 106),Z7749,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3645,(R (R Z5731 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5774 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),Z6843,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2433,Z7834,Z2433,Z2433⟩,Z3787⟩,⟨⟨(R u4 Z341 4),Z5958,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1633 96),Z7028,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2670,Z4608⟩,⟨⟨(R u14 Z663 14),Z6310,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u117 Z1900 117),Z7190,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2906 u128 128),(R (R (R Z5379 u90 90) u106 106) u124 124)⟩,⟨⟨(R u68 Z1004 68),Z6610,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2071,Z7486,Z2071,Z2071⟩,(R u64 Z3267 64),(R (R (R Z5561 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5796,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1349,(R Z6879 u46 46),Z1349,Z1349⟩,Z2472,(R (R Z4158 u45 45) u109 109)⟩,⟨⟨(R u68 Z379 68),Z6022,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1689 65),Z7073,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),Z4716⟩,⟨⟨(R u15 (R u13 Z720 13) 15),Z6366,(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨Z1968,Z7236,Z1968,Z1968⟩,(R u121 Z2940 121),(R (R Z5409 u90 90) u124 124)⟩,⟨⟨Z1087,(R Z6690 u46 46),Z1087,Z1087⟩,⟨Z2196,Z7576,Z2196,Z2196⟩,Z3424,(R Z5586 u29 29)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5832 u45 45) u109 109) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1415 u32 32),Z6934,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R Z2504 u128 128),(R Z4374 u29 29)⟩,⟨⟨Z535,Z6094,Z535,Z535⟩,⟨Z1787,(R Z7114 u46 46),Z1787,Z1787⟩,(R u53 Z2759 53),(R Z5103 u29 29)⟩,⟨⟨(R u65 Z851 65),Z6450,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2009,Z7280,Z2009,Z2009⟩,(R u57 Z3015 57),(R (R Z5481 u45 45) u109 109)⟩,⟨⟨Z1126,Z6742,Z1126,Z1126⟩,⟨Z2239,(R Z7693 u46 46),Z2239,Z2239⟩,Z3568,(R Z5699 u124 124)⟩⟩,⟨⟨⟨(R u14 Z243 14),Z5856,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u14 Z1520 14),Z6992,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2607,Z4528⟩,⟨⟨(R u68 Z574 68),Z6174,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1833 4),Z7139,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2833 117),(R Z5191 u124 124)⟩,⟨⟨(R u87 Z948 87),Z6538,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2033,Z7450,Z2033,Z2033⟩,(R Z3183 u46 46),(R Z5507 u124 124)⟩,⟨⟨(R u87 Z1179 87),Z6788,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7755 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3677,(R Z5744 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5780 u106 106) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1279 121),Z6850,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z7843 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3833⟩,⟨⟨(R u4 Z351 4),Z5978,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1638 96),Z7038,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2695,(R (R Z4634 u45 45) u109 109)⟩,⟨⟨(R u15 (R u13 Z706 13) 15),Z6322,(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨Z1924,Z7195,Z1924,Z1924⟩,(R Z2910 u128 128),(R (R (R Z5393 u45 45) u90 90) u109 109)⟩,⟨⟨(R u68 Z1012 68),Z6630,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2078,Z7513,Z2078,Z2078⟩,(R u64 Z3275 64),(R (R (R Z5565 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5802,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1373,(R Z6897 u46 46),Z1373,Z1373⟩,Z2482,Z4182⟩,⟨⟨(R u65 Z427 65),Z6046,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,Z7079,Z1729,Z1729⟩,(R u117 Z2740 117),Z4720⟩,⟨⟨(R u15 Z724 15),(R Z6386 u46 46),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1973,Z7250,Z1973,Z1973⟩,(R u121 Z2945 121),(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z1105,Z6716,Z1105,Z1105⟩,⟨Z2216,Z7641,Z2216,Z2216⟩,Z3489,(R Z5665 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5836 u45 45) u109 109) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1425 96),Z6941,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u121 (R u117 Z2538 117) 121),(R Z4398 u29 29)⟩,⟨⟨(R Z545 u79 79),Z6122,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1802,Z7120,Z1802,Z1802⟩,(R u117 Z2780 117),(R Z5113 u29 29)⟩,⟨⟨Z887,(R Z6478 u46 46),Z887,Z887⟩,⟨Z2013,(R Z7287 u46 46),Z2013,Z2013⟩,(R u121 Z3039 121),(R (R Z5487 u45 45) u109 109)⟩,⟨⟨(R u87 Z1160 87),Z6746,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2245,Z7702,Z2245,Z2245⟩,Z3585,Z5718⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z5861 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1541 96),(R Z6997 u46 46),(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2623,(R Z4562 u106 106)⟩,⟨⟨(R u68 Z583 68),Z6190,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1838 4),Z7143,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2843 117),(R (R Z5324 u90 90) u124 124)⟩,⟨⟨(R u4 Z973 4),(R Z6556 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2053,Z7459,Z2053,Z2053⟩,(R Z3206 u128 128),(R (R Z5529 u29 29) u124 124)⟩,⟨⟨(R Z1208 u32 32),Z6796,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z7761,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3707,(R Z5751 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5786 u106 106) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1300,Z6854,Z1300,Z1300⟩,Z2454,Z3868⟩,⟨⟨(R u68 Z365 68),Z5994,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1646 96),Z7043,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2705,Z4672⟩,⟨⟨(R u15 Z710 15),(R Z6336 u46 46),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1949 u46 46),Z7199,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2931 121),(R Z5398 u90 90)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z6646,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2082,Z7520,Z2082,Z2082⟩,Z3333,(R Z5573 u29 29)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5808 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1378,Z6907,Z1378,Z1378⟩,Z2489,(R Z4266 u90 90)⟩,⟨⟨(R u14 Z459 14),Z6066,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1750,Z7089,Z1750,Z1750⟩,(R u117 Z2744 117),(R Z4728 u124 124)⟩,⟨⟨(R u14 Z773 14),Z6406,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1977,Z7259,Z1977,Z1977⟩,(R u57 Z2953 57),(R (R (R Z5423 u29 29) u45 45) u109 109)⟩,⟨⟨Z1114,Z6728,Z1114,Z1114⟩,⟨Z2224,(R Z7674 u46 46),Z2224,Z2224⟩,Z3503,(R (R Z5672 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5840 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1496 u77 77),Z6948,(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2560,Z4480⟩,⟨⟨(R u4 Z554 4),Z6138,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1815,Z7125,Z1815,Z1815⟩,(R u117 Z2784 117),Z5158⟩,⟨⟨(R Z914 u90 90),Z6498,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2023,Z7428,Z2023,Z2023⟩,(R u64 Z3070 64),Z5494⟩,⟨⟨(R u87 Z1166 87),Z6759,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2267,Z7724,Z2267,Z2267⟩,Z3639,Z5723⟩⟩,⟨⟨⟨(R u87 Z310 87),Z5865,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u96 Z1580 96),Z7004,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2649,(R (R Z4580 u106 106) u124 124)⟩,⟨⟨(R u68 Z590 68),Z6214,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1854 68),Z7158,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 (R u87 Z2847 87) 117),(R (R (R (R Z5332 u29 29) u45 45) u90 90) u109 109)⟩,⟨⟨(R u4 Z982 4),Z6578,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2059,Z7471,Z2059,Z2059⟩,Z3257,(R (R Z5544 u29 29) u106 106)⟩,⟨⟨(R u96 (R u87 Z1216 87) 96),Z6823,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u15 Z2408 15),Z7789,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3725,(R (R Z5758 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5768 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1226 96),(R Z6835 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u15 Z2420 15),Z7824,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3780⟩,⟨⟨(R u4 Z335 4),Z5871,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z7023 u46 46),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2667,Z4596⟩,⟨⟨(R u14 (R u13 Z657 13) 14),Z6298,(R u14 (R u13 Z657 13) 14),(R u14 (R u13 Z657 13) 14)⟩,⟨(R u68 Z1863 68),Z7165,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2878,(R (R Z5339 u29 29) u90 90)⟩,⟨⟨(R u4 Z990 4),Z6594,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2066,(R Z7479 u46 46),Z2066,Z2066⟩,Z3263,(R (R Z5556 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5793 u45 45) u109 109) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1341,(R Z6874 u46 46),Z1341,Z1341⟩,Z2463,(R Z4126 u90 90)⟩,⟨⟨(R u68 Z373 68),(R Z6014 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7070,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R Z2717 u124 124),(R Z4682 u124 124)⟩,⟨⟨(R u15 (R u13 Z717 13) 15),Z6354,(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨Z1964,Z7229,Z1964,Z1964⟩,(R u121 Z2937 121),(R Z5404 u90 90)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z6674 u46 46),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2159 u46 46),Z7528,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3357,(R Z5583 u29 29)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5822 u45 45) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1392,Z6912,Z1392,Z1392⟩,(R Z2501 u128 128),(R Z4310 u90 90)⟩,⟨⟨(R u15 Z512 15),(R Z6086 u46 46),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1764 u106 106),(R Z7103 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2752 117),(R Z5084 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6430,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1998,(R Z7274 u46 46),Z1998,Z1998⟩,(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z5467 u106 106)⟩,⟨⟨Z1123,Z6739,Z1123,Z1123⟩,⟨Z2236,Z7689,Z2236,Z2236⟩,Z3548,Z5694⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5852,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u14 Z1517 14),Z6979,(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2598,Z4512⟩,⟨⟨(R u4 Z563 4),(R Z6156 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1827 4),(R Z7133 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2789 117),Z5188⟩,⟨⟨(R Z940 u23 23),Z6522,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2028,(R Z7440 u46 46),Z2028,Z2028⟩,(R u121 (R u117 Z3142 117) 121),(R Z5503 u124 124)⟩,⟨⟨(R u87 Z1176 87),Z6783,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7750 u46 46),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3649,Z5738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5775 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1274 121),(R Z6844 u46 46),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2435,(R Z7837 u46 46),Z2435,Z2435⟩,Z3799⟩,⟨⟨(R u4 Z345 4),Z5962,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1634 96),(R Z7031 u46 46),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2671,(R Z4609 u124 124)⟩,⟨⟨(R u14 Z664 14),Z6314,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u117 Z1903 117),Z7192,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2907 u128 128),(R (R Z5380 u90 90) u106 106)⟩,⟨⟨(R u68 Z1006 68),(R Z6614 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2073,Z7490,Z2073,Z2073⟩,(R u64 Z3269 64),(R (R (R Z5562 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5797,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,(R u64 Z2473 64),Z4166⟩,⟨⟨(R u65 Z415 65),Z6030,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),Z7076,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2737 117),Z4717⟩,⟨⟨(R u15 (R u13 Z721 13) 15),Z6370,(R u15 (R u13 Z721 13) 15),(R u15 (R u13 Z721 13) 15)⟩,⟨Z1970,Z7238,Z1970,Z1970⟩,(R u121 Z2942 121),(R (R Z5412 u90 90) u124 124)⟩,⟨⟨Z1088,(R Z6692 u46 46),Z1088,Z1088⟩,⟨Z2198,Z7578,Z2198,Z2198⟩,Z3427,Z5659⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5833 u45 45) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1418,Z6937,Z1418,Z1418⟩,(R Z2506 u128 128),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨(R Z540 u79 79),Z6102,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1788,Z7116,Z1788,Z1788⟩,(R u53 Z2760 53),(R (R (R Z5107 u29 29) u45 45) u109 109)⟩,⟨⟨Z859,Z6454,Z859,Z859⟩,⟨Z2010,Z7281,Z2010,Z2010⟩,(R u121 Z3036 121),(R (R Z5484 u45 45) u109 109)⟩,⟨⟨Z1127,Z6743,Z1127,Z1127⟩,⟨Z2240,Z7694,Z2240,Z2240⟩,Z3569,(R Z5702 u124 124)⟩⟩,⟨⟨⟨(R u14 Z248 14),Z5858,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 Z1528 96),Z6994,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2608,Z4552⟩,⟨⟨(R u68 Z577 68),Z6178,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1834 4),Z7140,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2834 117),Z5192⟩,⟨⟨(R u87 Z961 87),Z6546,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2038,Z7451,Z2038,Z2038⟩,Z3203,Z5508⟩,⟨⟨(R u87 Z1180 87),(R Z6789 u46 46),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2388,Z7756,Z2388,Z2388⟩,Z3683,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5783 u106 106) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1280 121),Z6851,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7844 u46 46),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3854⟩,⟨⟨(R u4 Z352 4),Z5982,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1640 96),Z7039,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2698,(R (R (R Z4638 u45 45) u109 109) u124 124)⟩,⟨⟨(R u15 (R u13 Z707 13) 15),Z6326,(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨Z1937,Z7196,Z1937,Z1937⟩,(R Z2911 u128 128),(R (R (R (R Z5394 u45 45) u90 90) u109 109) u124 124)⟩,⟨⟨(R u68 Z1013 68),Z6634,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2079,Z7514,Z2079,Z2079⟩,(R u64 Z3276 64),(R Z5568 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5803,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1375,Z6898,Z1375,Z1375⟩,Z2484,Z4186⟩,⟨⟨(R u65 Z428 65),Z6050,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1734,Z7080,Z1734,Z1734⟩,(R u117 Z2741 117),(R Z4722 u124 124)⟩,⟨⟨(R u15 Z725 15),Z6390,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1974,Z7252,Z1974,Z1974⟩,(R u57 Z2949 57),(R (R Z5416 u90 90) u124 124)⟩,⟨⟨Z1108,Z6719,Z1108,Z1108⟩,⟨Z2220,Z7649,Z2220,Z2220⟩,Z3495,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5837 u45 45) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1426 96),(R Z6942 u46 46),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4406 u29 29)⟩,⟨⟨Z546,Z6126,Z546,Z546⟩,⟨Z1808,Z7122,Z1808,Z1808⟩,(R u117 Z2781 117),(R Z5114 u29 29)⟩,⟨⟨Z888,Z6482,Z888,Z888⟩,⟨Z2018,Z7290,Z2018,Z2018⟩,(R u121 Z3040 121),Z5490⟩,⟨⟨(R u87 Z1161 87),Z6749,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2248,Z7703,Z2248,Z2248⟩,Z3613,Z5719⟩⟩,⟨⟨⟨(R Z279 u78 78),Z5862,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6998,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,Z2634,(R Z4574 u106 106)⟩,⟨⟨(R u68 Z586 68),Z6202,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1848 68),(R Z7148 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2844 117),(R Z5326 u90 90)⟩,⟨⟨(R u4 Z976 4),Z6558,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2055,(R Z7464 u46 46),Z2055,Z2055⟩,(R Z3207 u128 128),(R Z5533 u29 29)⟩,⟨⟨(R u96 (R u87 Z1210 87) 96),(R Z6802 u46 46),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z7766,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3710,Z5752⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5787 u106 106) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1302,(R Z6859 u46 46),Z1302,Z1302⟩,Z2459,Z3873⟩,⟨⟨(R u68 Z366 68),Z5998,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1649 96),Z7044,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2713 u124 124),Z4674⟩,⟨⟨(R u15 Z712 15),Z6338,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1954,Z7200,Z1954,Z1954⟩,(R u121 Z2932 121),(R Z5399 u90 90)⟩,⟨⟨(R u117 Z1056 117),Z6654,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),Z7522,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,(R (R Z5574 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5811 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1388,Z6908,Z1388,Z1388⟩,Z2491,(R (R (R Z4282 u45 45) u90 90) u109 109)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6070,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1760 u106 106),(R Z7091 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2745 117),Z4730⟩,⟨⟨(R u96 Z803 96),Z6414,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1982,Z7260,Z1982,Z1982⟩,(R u57 Z2954 57),(R Z5424 u29 29)⟩,⟨⟨Z1116,Z6733,Z1116,Z1116⟩,⟨Z2225,Z7675,Z2225,Z2225⟩,Z3505,Z5675⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5843,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1497 u77 77),Z6961,(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2576,Z4490⟩,⟨⟨(R u4 Z555 4),Z6142,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1817,Z7126,Z1817,Z1817⟩,(R u117 Z2785 117),(R (R Z5166 u45 45) u109 109)⟩,⟨⟨(R Z915 u90 90),Z6502,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2024,(R Z7430 u46 46),Z2024,Z2024⟩,(R u64 Z3071 64),(R Z5496 u124 124)⟩,⟨⟨(R u87 Z1167 87),(R Z6760 u46 46),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2273,Z7730,Z2273,Z2273⟩,Z3641,(R (R Z5725 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u87 Z317 87),(R Z5866 u124 124),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z7005 u46 46),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,Z2660,(R Z4586 u106 106)⟩,⟨⟨(R u68 Z592 68),(R Z6218 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1857 68),(R Z7159 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 (R u87 Z2848 87) 117),(R (R Z5333 u29 29) u90 90)⟩,⟨⟨(R u4 Z984 4),Z6582,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2061,Z7474,Z2061,Z2061⟩,(R Z3258 u128 128),(R (R Z5547 u29 29) u106 106)⟩,⟨⟨(R u96 (R u87 Z1217 87) 96),(R Z6825 u46 46),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u15 Z2410 15),(R Z7791 u46 46),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3729,(R (R (R Z5761 u45 45) u106 106) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5770 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1228 96),Z6839,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u15 Z2421 15),(R Z7827 u46 46),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3782⟩,⟨⟨(R u4 Z339 4),(R Z5872 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1594 87),Z7024,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2668,Z4600⟩,⟨⟨(R u14 (R u13 Z658 13) 14),Z6302,(R u14 (R u13 Z658 13) 14),(R u14 (R u13 Z658 13) 14)⟩,⟨(R u68 Z1864 68),(R Z7167 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u64 Z2879 64),(R (R Z5375 u90 90) u106 106)⟩,⟨⟨(R u68 Z999 68),Z6602,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2067,Z7480,Z2067,Z2067⟩,(R u64 Z3265 64),(R (R (R Z5559 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5794 u45 45) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1346,Z6876,Z1346,Z1346⟩,(R u64 Z2464 64),Z4130⟩,⟨⟨(R u68 Z377 68),(R Z6016 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7071,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R Z2718 u124 124),Z4696⟩,⟨⟨(R u15 (R u13 Z718 13) 15),Z6358,(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨Z1965,Z7232,Z1965,Z1965⟩,(R u121 Z2938 121),(R (R Z5405 u90 90) u124 124)⟩,⟨⟨(R u117 Z1067 117),Z6678,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2189,Z7529,Z2189,Z2189⟩,Z3359,(R (R Z5584 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5825 u45 45) u109 109) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,(R Z6913 u46 46),Z1394,Z1394⟩,Z2502,Z4346⟩,⟨⟨(R Z517 u9 9),(R Z6088 u46 46),(R Z517 u9 9),(R Z517 u9 9)⟩,⟨Z1765,Z7108,Z1765,Z1765⟩,(R u53 Z2757 53),(R Z5087 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z6434 u46 46),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2007,Z7275,Z2007,Z2007⟩,(R u57 Z3002 57),(R Z5468 u106 106)⟩,⟨⟨Z1124,Z6740,Z1124,Z1124⟩,⟨Z2237,Z7691,Z2237,Z2237⟩,Z3550,(R Z5695 u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5854 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1518,Z6982,Z1518,Z1518⟩,Z2601,Z4520⟩,⟨⟨(R u4 Z564 4),Z6158,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1828 4),Z7134,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2805,Z5189⟩,⟨⟨Z941,Z6526,Z941,Z941⟩,⟨Z2029,Z7447,Z2029,Z2029⟩,(R u121 (R u117 Z3149 117) 121),Z5505⟩,⟨⟨(R u87 Z1177 87),Z6784,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7751,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3651,Z5739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5776 u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1276 121),Z6845,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2444,(R Z7838 u46 46),Z2444,Z2444⟩,Z3823⟩,⟨⟨(R u4 Z346 4),Z5970,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1635 96),(R Z7032 u46 46),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2677,Z4620⟩,⟨⟨(R u14 Z666 14),Z6316,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u117 Z1909 117),Z7193,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2908,(R Z5383 u90 90)⟩,⟨⟨(R u68 Z1008 68),Z6618,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2076,Z7501,Z2076,Z2076⟩,(R u64 Z3270 64),(R (R (R (R Z5563 u29 29) u45 45) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5798,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1370,Z6886,Z1370,Z1370⟩,(R u64 Z2474 64),(R Z4178 u124 124)⟩,⟨⟨(R u65 Z421 65),Z6034,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1706,Z7077,Z1706,Z1706⟩,(R u117 Z2738 117),Z4718⟩,⟨⟨(R u15 Z722 15),Z6374,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1971,(R Z7244 u46 46),Z1971,Z1971⟩,(R u121 Z2943 121),(R Z5413 u90 90)⟩,⟨⟨Z1093,(R Z6694 u46 46),Z1093,Z1093⟩,⟨Z2207,Z7586,Z2207,Z2207⟩,Z3428,(R Z5660 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5834 u45 45) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1419 u32 32),Z6938,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u57 (R u53 Z2512 53) 57),(R (R (R Z4390 u29 29) u45 45) u109 109)⟩,⟨⟨(R Z541 u79 79),Z6110,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1789,Z7118,Z1789,Z1789⟩,(R u53 Z2762 53),(R Z5111 u29 29)⟩,⟨⟨Z882,Z6462,Z882,Z882⟩,⟨Z2011,(R Z7283 u46 46),Z2011,Z2011⟩,(R u121 Z3037 121),(R (R (R Z5485 u45 45) u109 109) u124 124)⟩,⟨⟨Z1128,(R Z6744 u46 46),Z1128,Z1128⟩,⟨Z2241,Z7695,Z2241,Z2241⟩,Z3570,(R Z5713 u106 106)⟩⟩,⟨⟨⟨Z264,Z5859,Z264,Z264⟩,⟨(R u96 Z1530 96),Z6995,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2611,(R Z4556 u106 106)⟩,⟨⟨(R u68 Z580 68),Z6182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1836 4),(R Z7141 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2835 117),(R (R Z5313 u29 29) u90 90)⟩,⟨⟨Z967,Z6550,Z967,Z967⟩,⟨Z2044,(R Z7457 u46 46),Z2044,Z2044⟩,Z3204,(R (R (R Z5524 u29 29) u45 45) u109 109)⟩,⟨⟨(R u87 Z1181 87),Z6790,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7759 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3691,Z5749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5784 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),(R Z6852 u46 46),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2452 u79 79),Z7846,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3861⟩,⟨⟨(R u4 Z353 4),Z5986,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1643 96),Z7040,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2699,(R (R Z4642 u45 45) u109 109)⟩,⟨⟨(R u15 (R u13 Z708 13) 15),Z6330,(R u15 (R u13 Z708 13) 15),(R u15 (R u13 Z708 13) 15)⟩,⟨(R Z1945 u46 46),Z7197,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2929 57),(R (R (R Z5395 u45 45) u90 90) u109 109)⟩,⟨⟨(R u68 Z1015 68),(R Z6638 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2080,Z7516,Z2080,Z2080⟩,(R u64 Z3278 64),(R Z5570 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5804 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1376,Z6902,Z1376,Z1376⟩,Z2485,(R Z4254 u90 90)⟩,⟨⟨(R Z436 u77 77),Z6054,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1735,Z7085,Z1735,Z1735⟩,(R u117 Z2742 117),(R Z4724 u124 124)⟩,⟨⟨Z758,Z6394,Z758,Z758⟩,⟨Z1975,(R Z7253 u46 46),Z1975,Z1975⟩,(R u57 Z2951 57),(R Z5417 u90 90)⟩,⟨⟨Z1110,Z6721,Z1110,Z1110⟩,⟨Z2221,Z7657,Z2221,Z2221⟩,Z3498,(R Z5667 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5838,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1444 u90 90) u124 124),Z6943,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4410 u29 29) u124 124)⟩,⟨⟨(R u4 Z548 4),Z6130,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1813,Z7123,Z1813,Z1813⟩,(R u117 Z2782 117),Z5139⟩,⟨⟨(R Z911 u90 90),Z6486,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2020,(R Z7407 u46 46),Z2020,Z2020⟩,(R u121 Z3041 121),Z5492⟩,⟨⟨(R u87 Z1163 87),Z6753,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2254,(R Z7714 u46 46),Z2254,Z2254⟩,Z3620,Z5720⟩⟩,⟨⟨⟨(R Z280 u78 78),(R Z5863 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1553,Z6999,Z1553,Z1553⟩,Z2646,(R Z4576 u106 106)⟩,⟨⟨(R u68 Z587 68),Z6206,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1851 68),Z7150,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u87 Z2845 87) 117),(R (R Z5328 u29 29) u90 90)⟩,⟨⟨(R u4 Z978 4),Z6562,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2056,Z7468,Z2056,Z2056⟩,(R Z3208 u128 128),(R (R (R Z5534 u29 29) u45 45) u109 109)⟩,⟨⟨(R u87 Z1212 87),(R Z6814 u46 46),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7784,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3713,(R Z5755 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5788 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1305,(R Z6865 u46 46),Z1305,Z1305⟩,(R u64 Z2460 64),Z3876⟩,⟨⟨(R u68 Z367 68),Z6002,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7048,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2714 u124 124),Z4676⟩,⟨⟨(R u15 Z713 15),Z6340,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1959,Z7204,Z1959,Z1959⟩,(R u121 Z2933 121),(R Z5401 u90 90)⟩,⟨⟨(R u117 Z1058 117),(R Z6658 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2123 121),Z7525,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,(R Z5576 u29 29)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5819 u45 45) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1389,Z6909,Z1389,Z1389⟩,Z2493,(R Z4290 u90 90)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z6074,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1761,Z7093,Z1761,Z1761⟩,(R u117 Z2747 117),Z4732⟩,⟨⟨(R u96 Z804 96),Z6418,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1984,(R Z7261 u46 46),Z1984,Z1984⟩,(R u57 Z2955 57),(R (R Z5428 u29 29) u124 124)⟩,⟨⟨Z1118,Z6736,Z1118,Z1118⟩,⟨Z2228,(R Z7683 u46 46),Z2228,Z2228⟩,Z3530,(R Z5677 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5847 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1498 u77 77),Z6972,(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2581,Z4500⟩,⟨⟨(R u4 Z557 4),Z6146,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1818,Z7128,Z1818,Z1818⟩,(R u117 Z2786 117),(R (R (R Z5169 u45 45) u109 109) u124 124)⟩,⟨⟨(R Z916 u90 90),Z6510,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z2025,Z7431,Z2025,Z2025⟩,Z3072,Z5498⟩,⟨⟨(R u87 Z1169 87),Z6761,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2275,Z7738,Z2275,Z2275⟩,Z3642,(R (R (R Z5729 u45 45) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u87 Z323 87),(R Z5867 u124 124),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u96 Z1583 96),Z7006,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2661,(R Z4588 u106 106)⟩,⟨⟨(R u14 (R u13 Z653 13) 14),Z6222,(R u14 (R u13 Z653 13) 14),(R u14 (R u13 Z653 13) 14)⟩,⟨(R u68 Z1859 68),Z7161,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2859,(R (R Z5334 u29 29) u90 90)⟩,⟨⟨(R u4 Z986 4),(R Z6588 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2062,(R Z7475 u46 46),Z2062,Z2062⟩,(R Z3259 u128 128),(R (R (R Z5548 u29 29) u106 106) u124 124)⟩,⟨⟨Z1221,Z6827,Z1221,Z1221⟩,⟨(R u15 Z2411 15),(R Z7792 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3756,(R (R (R (R Z5765 u45 45) u106 106) u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19378 ok19378)
