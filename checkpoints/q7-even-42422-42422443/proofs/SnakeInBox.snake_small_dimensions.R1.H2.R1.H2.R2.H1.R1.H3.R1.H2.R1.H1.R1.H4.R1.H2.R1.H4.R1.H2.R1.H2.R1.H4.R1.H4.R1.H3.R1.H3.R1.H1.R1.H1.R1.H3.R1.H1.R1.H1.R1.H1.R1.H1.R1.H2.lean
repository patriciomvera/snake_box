import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34268 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 8560136008302017871892) (lf 90117)) (node (lf 10846892702916925472774) (lf 963882476215304220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399365) (lf 963865985285799982) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 1135023662652391508) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812062219) (lf 10604306544) (lf 118757591285786) (lf 1812062219)) (node (lf 131404458745999) (lf 1026916383156109358) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 9371972909123995729972) (lf 14027448525) (lf 14027448525)) (node (lf 16443547861) (lf 1022408384810631188) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403111059) (lf 1135009369605242938) (lf 882806693846089784) (lf 10403111059)) (node (lf 12416516248) (lf 10604183642) (lf 12416516248) (lf 12416516248)) (node (lf 12691900403601495359512) (lf 139653412798566) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3383707) (lf 1022435875957178438) (lf 3383707) (lf 3383707))) (node (node (lf 837756402512576650) (lf 113260301500444) (lf 17181409340) (lf 837756402512576650)) (node (lf 4228358177) (lf 116555749425196) (lf 4228358177) (lf 4228358177)) (node (lf 9076843046387410583718) (lf 1135019264605634636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 108861046964236) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3391859) (lf 7674566193072293806102) (lf 1204359)) (node (lf 11342766245) (lf 116555749425180) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1135002771931463726) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856913489) (lf 1135024762164019286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000833945388945089052676) (lf 1035923580733145134) (lf 101165807632416) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 13691502668) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 113263388508236) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 124806382174234) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810731505810817156) (lf 1035941170838618119) (lf 1044939578966605886) (lf 810731505810817156)) (node (lf 103916399583387) (lf 95663551791148) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451407) (lf 927843783860142138) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 5903597691702104670220) (lf 3195157) (lf 3195157))) (node (node (lf 88521357615247) (lf 117653515894812) (lf 8560226106682844512324) (lf 88521357615247)) (node (lf 8338874188302428700867) (lf 1144039658134208556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659625) (lf 954876378217087054) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260743) (lf 7674566188674247294990) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 3441021) (lf 828744801116946454) (lf 1613957)) (node (lf 3154468875) (lf 1035953265466703900) (lf 3154468875) (lf 3154468875)) (node (lf 8707800064226900869260) (lf 8412553066105004310580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 1135032458745348196) (lf 679987) (lf 679987))) (node (node (lf 7600770206283894702214) (lf 13691297868) (lf 17181179936) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 1026922980225876026) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109380) (lf 13825409102) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1711436586065690684) (lf 1022435873675477028) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1253401) (lf 117656670568534) (lf 127555160834142) (lf 1253401)) (node (lf 33539064438813) (lf 14362001452) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 9298122885732774887482) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 792716007184711692) (lf 3244321) (lf 3244321))) (node (node (lf 2214830105) (lf 954862082686615580) (lf 127557308317776) (lf 2214830105)) (node (lf 8412670172896167501956) (lf 125356003328046) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 614443) (lf 1144027563506221134) (lf 614443) (lf 614443)) (node (lf 3391829) (lf 7674728318260832927758) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1384583) (lf 1105948) (lf 828759098794639386) (lf 1384583)) (node (lf 34637770743823) (lf 112160789856300) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 7896161325630509187124) (lf 131405666967695) (lf 131405666967695)) (node (lf 1728691) (lf 15234859020) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1106032) (lf 118758262374436) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 113260301779022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 138552827412566) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953199) (lf 1859760) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416393365) (lf 1135032459349426276) (lf 118759604551736) (lf 12416393365)) (node (lf 138551150198964) (lf 1144016568389681196) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 9371873843126332932172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 846773496364630028) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 917532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 918829989548884014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 9371909876321398472788) (lf 7584194661) (lf 7584194661)) (node (lf 3490139) (lf 7010483405318030360596) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3391851) (lf 114359142055956) (lf 548871)) (node (lf 783718705347707014) (lf 112157702848540) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1026916379263713326) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 117655797973078) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 139648581017726) (lf 17181130778) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1144009973467955246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 1144013269855305780) (lf 14027432137) (lf 14027432137)) (node (lf 8523817079) (lf 1022435872601735188) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 112159112249420) (lf 1044936280431722552) (lf 14161240211)) (node (lf 34638576115739) (lf 125354929750116) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384921) (lf 16912449656) (lf 14564384921) (lf 14564384921)) (node (lf 3260681) (lf 1022435876628267088) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 125354929586204) (lf 118760007204926) (lf 15944730714125)) (node (lf 1441185969646010400) (lf 1035945568885194796) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66527500755045) (lf 1026932873280389196) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 118756651761676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3252619) (lf 6936714444521079078934) (lf 1335443)) (node (lf 11879653541) (lf 1026938369496236060) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 113261777895476) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657386792662171728) (lf 125352379449434) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 112159850864772) (lf 1135002771930857477) (lf 8560136014899087638560) (lf 112159850864772)) (node (lf 12148170899) (lf 1294426) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 125358016593996) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496542763149099064) (lf 1022435873004388378) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1237015) (lf 1135020364721520718) (lf 936857585956028486) (lf 1237015)) (node (lf 9224227824150620029082) (lf 837768490630152236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564335777) (lf 9298086856935755857978) (lf 14564335777) (lf 14564335777)) (node (lf 3211543) (lf 7674485122781442850828) (lf 3211543) (lf 3211543))) (node (node (lf 105014166282383) (lf 8053424156) (lf 17181474884) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 963883575995449422) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440973) (lf 828759097989333006) (lf 3440973) (lf 3440973)))) (node (node (node (lf 319495) (lf 3359103) (lf 1153025968278323222) (lf 319495)) (node (lf 12550758563) (lf 126451354222620) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 918833286070501428) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 126451891175526) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 14228168788) (lf 846773497975242788) (lf 1187857)) (node (lf 101716973740181) (lf 1144016570537721914) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 14227816532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153060609606975724) (lf 1022425978204897318) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5972893719) (lf 117655797940231) (lf 8560136028093227171896) (lf 5972893719)) (node (lf 4094074909) (lf 917548) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 102262635184186) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 792718206208000012) (lf 3195173) (lf 3195173))) (node (node (lf 10805829777) (lf 98963563118620) (lf 127557845188696) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 138550143057966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 9371972923417646891086) (lf 1941707) (lf 1941707)) (node (lf 3539285) (lf 9530228750) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384581) (lf 126452897726492) (lf 1044931880908816410) (lf 1384581)) (node (lf 11142328850567594852366) (lf 10603937836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 936862535504150670) (lf 9298113875234985246772) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131109) (lf 1022399588314824718) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027202705) (lf 16912449541) (lf 828759099599945766) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 116558836662356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 917594) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099734106302) (lf 1022435875017654328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 17181376568) (lf 14564139161)) (node (lf 4228341807) (lf 112158239719468) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 9371900864724097204300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277107) (lf 11812306956) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414891845003001860) (lf 918836583665713180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 927837186790375470) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 1135023662652145748) (lf 8389501029) (lf 8389501029)) (node (lf 3277151) (lf 90169885884436) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 127553281785876) (lf 548883)) (node (lf 1035923583015338118) (lf 954876376337989660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 1135002771931217966) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 1026938370838528086) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 8926216236) (lf 828759099197292576) (lf 11476885643)) (node (lf 11879694504) (lf 927840489888661556) (lf 11879694504) (lf 11879694504)) (node (lf 5839167571) (lf 117660227125306) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 1022425977131155478) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004497941) (lf 112158239719431) (lf 891816092124102716) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 138549069316208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909840411) (lf 918836584605384762) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 15235481688) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 139648580960284) (lf 17181425726) (lf 33537319477269)) (node (lf 1597507) (lf 1144031961552699436) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 9298194953222417596492) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 17181016076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3449251) (lf 11812388886) (lf 1089541)) (node (lf 15637815465) (lf 1135024762163740700) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 125356405981236) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 1135033558256894042) (lf 958563) (lf 958563))) (node (node (lf 9961593105863934074886) (lf 954862082686615557) (lf 8560172043696106668064) (lf 9961593105863934074886)) (node (lf 1482805) (lf 1294456) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 138552156323916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 124806382223392) (lf 1007675) (lf 1007675))) (node (node (lf 1252047976952643590) (lf 1144027563506122759) (lf 13960085584) (lf 1252047976952643590)) (node (lf 1548349) (lf 98963563118636) (lf 1548349) (lf 1548349)) (node (lf 14497218720) (lf 8412670162993851039802) (lf 14497218720) (lf 14497218720)) (node (lf 3326231) (lf 5903624713299868942348) (lf 3326231) (lf 3326231))) (node (node (lf 105014031999119) (lf 927837185984806940) (lf 8560226107782356140102) (lf 105014031999119)) (node (lf 117111747322053) (lf 810743598491795502) (lf 117111747322053) (lf 117111747322053)) (node (lf 893027) (lf 963883578008715342) (lf 893027) (lf 893027)) (node (lf 3440975) (lf 1044931880103510030) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1368199) (lf 3473791) (lf 1153040261929697302) (lf 1368199)) (node (lf 33538124849165) (lf 139646433361948) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 7822347327737772490804) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023651) (lf 138546787582064) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1089626) (lf 1044931881579905060) (lf 2214731789)) (node (lf 103916265447589) (lf 1035940075085283404) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 14228062292) (lf 52232775720983) (lf 52232775720983)) (node (lf 1139548161054703804) (lf 1044959919260631078) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825475609) (lf 126450683035655) (lf 107764488110136) (lf 3825475609)) (node (lf 8389107741) (lf 918836583665713196) (lf 8389107741) (lf 8389107741)) (node (lf 107598678076771388835266596) (lf 1135009369001164858) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 6936696424625011425292) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 12482723868) (lf 15570108510) (lf 3422871587)) (node (lf 127008023060679) (lf 7896044228741662457902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1144027563506401358) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 7969669061156398088212) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646737) (lf 1294471) (lf 1153022670011826202) (lf 1646737)) (node (lf 105015240155303) (lf 138549069316140) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 963869283820683316) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 1022418280012775438) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 17046741118) (lf 103365233573926) (lf 1812111379)) (node (lf 8120639541) (lf 117658348109910) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 126459138850916) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249067261) (lf 12349038648) (lf 17249067261) (lf 17249067261))) (node (node (lf 10404224881745549475850) (lf 138547391594616) (lf 8560145037491505184828) (lf 10404224881745549475850)) (node (lf 105015911243935) (lf 963883575726948396) (lf 105015911243935) (lf 105015911243935)) (node (lf 131407277777095) (lf 963882477960216652) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 7231952416195958210572) (lf 3473717) (lf 3473717))) (node (node (lf 125906229469349) (lf 102260621656092) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 927837188803641390) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 1026937271326900308) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 11812372500) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 84672461881366) (lf 1204357)) (node (lf 7046766631) (lf 113257751363612) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1035923579323858990) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 9298194958719975735382) (lf 17114718415) (lf 17114718415))) (node (node (lf 42334217674763) (lf 138547391594540) (lf 96767761432608) (lf 42334217674763)) (node (lf 11879645328) (lf 98966650617908) (lf 11879645328) (lf 11879645328)) (node (lf 6107586579) (lf 12483166266) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 124804636852246) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371656237060) (lf 963883578881130574) (lf 1044938479454978108) (lf 83418980840616371656237060)) (node (lf 105016045559979) (lf 1144052854421438588) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 9298077849736501100602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 15571116136) (lf 3244303) (lf 3244303))) (node (node (lf 10478020867438799962124) (lf 102258474057756) (lf 891820484667686980) (lf 10478020867438799962124)) (node (lf 13624713411) (lf 8053801004) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 1135019264605880396) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260741) (lf 6124994650483552600078) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3219847) (lf 7231952421693516349462) (lf 565253)) (node (lf 3959791659) (lf 7516930076) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 138550545711156) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 139646433427546) (lf 974931) (lf 974931))) (node (node (lf 96217938911371) (lf 98964972896308) (lf 8560226086891635212320) (lf 96217938911371)) (node (lf 33538930286613) (lf 927843788423544890) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 13825163342) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 124806382256164) (lf 2072701) (lf 2072701))) (node (node (lf 711652314142883974) (lf 1135023663256404052) (lf 140751985311832) (lf 711652314142883974)) (node (lf 8389107771) (lf 12482723884) (lf 8389107771) (lf 8389107771)) (node (lf 140751985574048) (lf 963872580879171642) (lf 140751985574048) (lf 140751985574048)) (node (lf 3490077) (lf 7010429357724455305228) (lf 3490077) (lf 3490077))) (node (node (lf 855771900802187406) (lf 1135002771930857500) (lf 1044943972181196870) (lf 855771900802187406)) (node (lf 7822338331541218279556) (lf 113261375242286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909387) (lf 1035941170838716494) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 828740403070435342) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598041) (lf 125353386082309) (lf 6936696432321592819738) (lf 598041)) (node (lf 11068532865973856059404) (lf 95668115193900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912858300615) (lf 8486430114392524308532) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056403) (lf 124806382059532) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 15435874309) (lf 1153022670682914852) (lf 10805715087)) (node (lf 134702591025317) (lf 1144026466142371916) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 125358687682646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 124807858749510) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 1035953267547095140) (lf 108863999754296) (lf 10805780631)) (node (lf 68723570745373) (lf 102260621656108) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497435301) (lf 9372080998813587701818) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391789) (lf 7231862344203410636812) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 14362001436) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 837765196256067630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 8486466160781729382484) (lf 2056363) (lf 2056363)) (node (lf 3359067) (lf 84672327663636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7379454317793767374980) (lf 117658348478550) (lf 107762474844186) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 918829992099020846) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 98964100300852) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852433461) (lf 15234875406) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 102263507599418) (lf 118758396592166) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 117658348355670) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 139653278580836) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 1044959920737026108) (lf 3416479) (lf 3416479))) (node (node (lf 86871821664394) (lf 98966650126364) (lf 114361826410556) (lf 86871821664394)) (node (lf 139650796044462) (lf 113257751363628) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 1026932871938129996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 103363488743436) (lf 3309881) (lf 3309881))) (node (node (lf 1026919682161262724) (lf 1135009369000722460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 9298113871936450363438) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 9298194957620464107604) (lf 16980484301) (lf 16980484301)) (node (lf 3506533) (lf 101165002326036) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 104463537258516) (lf 155653)) (node (lf 88859811084653856798556166) (lf 112156226453532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 963865985822670894) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 1144030862041350228) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 10604290168) (lf 1153040262198132762) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 95668115734574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 9298194940028278063156) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547829) (lf 1022418280415428628) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 927853682350473292) (lf 936849889374634040) (lf 12013723795)) (node (lf 101716906541208) (lf 139648580960346) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601361141784) (lf 983152) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178761) (lf 15235334214) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 116558836432924) (lf 882809986878046270) (lf 18143888236565)) (node (lf 4228325409) (lf 116556286296108) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 1144026463994593356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 114358605185036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3424627) (lf 7969714098252183502870) (lf 1204363)) (node (lf 11879653543) (lf 116556286296092) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1144009971320422446) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 1144031961552978006) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79174300680324) (lf 95666438012974) (lf 7010609512704666730528) (lf 79174300680324)) (node (lf 11289668610479358230546) (lf 13825720398) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164312) (lf 1022418280818081818) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954846693886673028) (lf 113258624057422) (lf 140750240481342) (lf 954846693886673028)) (node (lf 105015911276699) (lf 95665028186156) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 8412643141396086767674) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 792711609138135052) (lf 3227925) (lf 3227925))) (node (node (lf 105014166282395) (lf 6040158236) (lf 8560262135479863541828) (lf 105014166282395)) (node (lf 1613893) (lf 139646433361964) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 954876378753957966) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342663) (lf 87970459942926) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3473789) (lf 8560117995003019984918) (lf 1105927)) (node (lf 3959775243) (lf 125351842578460) (lf 3959775243) (lf 3959775243)) (node (lf 1062963875027697804) (lf 9297996781644673400884) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 1144039658134306916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842263877932630150) (lf 13825515598) (lf 140748226543648) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 102265185501242) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972894631594852500) (lf 138552290541646) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14020088513050675347516) (lf 15235055652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 117656804786262) (lf 17181311070) (lf 1677910037)) (node (lf 68723570860077) (lf 737324) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 9371909862027747311674) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 6789077436038792790028) (lf 3277089) (lf 3277089))) (node (node (lf 2214830097) (lf 963869282075574300) (lf 17181573200) (lf 2214830097)) (node (lf 1630279) (lf 126455514972206) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 8486529207877977800782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424597) (lf 882783598598979598) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646727) (lf 117656804573212) (lf 882802294323183642) (lf 1646727)) (node (lf 34637770711055) (lf 113260301500460) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 8412670159695316156468) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056518695862450) (lf 16845471756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 983045) (lf 127554355527716) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 113260301844558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 139652339056726) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 127558583976040) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877013) (lf 1144039658604183652) (lf 972878680890736696) (lf 14563877013)) (node (lf 16912982202) (lf 927853678659469356) (lf 16912982202) (lf 16912982202)) (node (lf 9003074083391570215076) (lf 8412670172889455689804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 882802293383659532) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 983068) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1035944469373599828) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 7969714097152671875092) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 118757188632596) (lf 155659)) (node (lf 8486285992611741450374) (lf 112158239719452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1035923578652672046) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 1135024762163773526) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 139648581034110) (lf 90170691190816) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 12080889908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 112162668904506) (lf 14027432081) (lf 14027432081)) (node (lf 8121147495) (lf 15234924564) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1026932874152804428) (lf 140749837828152) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 126454441377894) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 17046683768) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 15235416144) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 126454441230364) (lf 1153040264614051902) (lf 33537051025429)) (node (lf 175926021685280) (lf 117655261069356) (lf 175926021685280) (lf 175926021685280)) (node (lf 57731273498665) (lf 9371972922318135263308) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 1153040261258608652) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3375481) (lf 90170020102166) (lf 1597587)) (node (lf 12416524453) (lf 1035945568885194780) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 116560312827956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657386792662138960) (lf 1144039658134208602) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 7674701306558673305632) (lf 1171471)) (node (lf 12550824099) (lf 15302115428) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 126457528238156) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 15234973722) (lf 1024123) (lf 1024123))) (node (node (lf 1252013892092182534) (lf 1135020364855738446) (lf 13288996934) (lf 1252013892092182534)) (node (lf 9224227824150619963546) (lf 954862082686615596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248755873) (lf 9371873833230728282170) (lf 17248755873) (lf 17248755873)) (node (lf 3227927) (lf 78074720927756) (lf 3227927) (lf 3227927))) (node (node (lf 87421577519247) (lf 138546786959388) (lf 140750642462788) (lf 87421577519247)) (node (lf 117111747289283) (lf 7822230230848925761582) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108541313192) (lf 8412679181188222074958) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457357) (lf 936845489046421518) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 3383707) (lf 114359276273686) (lf 581639)) (node (lf 12550758539) (lf 126451891093532) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 8412634130898297126964) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007251) (lf 1135033558256975974) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 14362001413) (lf 936845490522816548) (lf 1140973581)) (node (lf 103915996995749) (lf 963882481047224396) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070629994644) (lf 125358553464916) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445872513900345131196) (lf 1022431475763118118) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214797333) (lf 117656804851798) (lf 1153024871048380472) (lf 2214797333)) (node (lf 8389107765) (lf 983084) (lf 8389107765) (lf 8389107765)) (node (lf 57731139018789) (lf 1135009369000984634) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 6936669403027247153164) (lf 3309861) (lf 3309861))) (node (node (lf 88521290481808) (lf 98964099989532) (lf 17181638744) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 139649654702126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 1035941172046774350) (lf 1941675) (lf 1941675)) (node (lf 3424599) (lf 17181032462) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 8926396444) (lf 140749300776986) (lf 1646725)) (node (lf 11142328850567594819598) (lf 125354929586220) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781587041621250719886) (lf 9371900851529957670964) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131093) (lf 1022401787338113038) (lf 8121131093) (lf 8121131093))) (node (node (lf 7674638256168252850316) (lf 16912523388) (lf 11812519974) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 116558836727892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 983130) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118619838) (lf 972878682836893752) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1269787) (lf 138547391594608) (lf 140749837156408) (lf 1269787)) (node (lf 8523341883) (lf 1135019264605519916) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 963882476483821644) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309875) (lf 96766419255308) (lf 3309875) (lf 3309875))) (node (node (lf 99517145063587) (lf 927843783054671900) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028807) (lf 8412643134799017001006) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 1144030862041104468) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 828759098391986196) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3408241) (lf 17181081620) (lf 548899)) (node (lf 1384489) (lf 963883575726948380) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 8486529190285791756334) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 9371972927815693402198) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 125353251864620) (lf 846773497706807328) (lf 13624369291)) (node (lf 97318457376912) (lf 954862087652933684) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107603027) (lf 12482986042) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 1022431474689376278) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 1135019265209892940) (lf 936852088397889596) (lf 46732801187861)) (node (lf 94905178115550791936065562) (lf 139648580960368) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 8412634134196832010298) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 124809066037336) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 95660598984732) (lf 140750239809598) (lf 33537319477261)) (node (lf 4765294659) (lf 125351037190188) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 9371981929517390020684) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 140746884366348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3473785) (lf 1044931880640380950) (lf 106501)) (node (lf 15637881001) (lf 1144031961552699420) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 126455917625396) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 138546787516506) (lf 958547) (lf 958547))) (node (node (lf 96217938927759) (lf 954862082686615559) (lf 108862389141536) (lf 96217938927759)) (node (lf 31339638579237) (lf 16912728188) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 139651667968076) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072827) (lf 15235022880) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 1026937272199315540) (lf 114361021218896) (lf 118207768879251)) (node (lf 4094124085) (lf 98964099989548) (lf 4094124085) (lf 4094124085)) (node (lf 17181638816) (lf 954865383100809274) (lf 17181638816) (lf 17181638816)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 7010483411371519295630) (lf 954858784151683100) (lf 13288325190) (lf 7010483411371519295630)) (node (lf 125907840344261) (lf 9297969756748374245422) (lf 125907840344261) (lf 125907840344261)) (node (lf 893003) (lf 9298122896727891165262) (lf 893003) (lf 893003)) (node (lf 3457359) (lf 7305739393590442262542) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 3506559) (lf 10067099670) (lf 1630343)) (node (lf 11068316684945203691532) (lf 138546787581980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232104501263) (lf 7896134304032744914996) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023635) (lf 1022395190134030348) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 737287) (lf 140749300858916) (lf 5435957261)) (node (lf 103916265447573) (lf 112160790151244) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 138552693194836) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 124806919225400) (lf 2089087) (lf 2089087))) (node (node (lf 5972959257) (lf 8926396506) (lf 1153029269094957112) (lf 5972959257)) (node (lf 33538661785629) (lf 927843783054671916) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307766132933) (lf 1144016568390123578) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 7010483400919983849484) (lf 3260711) (lf 3260711))) (node (node (lf 3422904355) (lf 13690830876) (lf 2097246) (lf 3422904355)) (node (lf 118211393151171) (lf 837765194242801710) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1135020364117508174) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 82473304375316) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384601) (lf 112160790339660) (lf 7010609509406131847194) (lf 1384601)) (node (lf 97318524477583) (lf 139648580960300) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9371909858729212428340) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1022425976594284558) (lf 8389566517) (lf 8389566517))) (node (node (lf 3422724115) (lf 17046683655) (lf 107763280150566) (lf 3422724115)) (node (lf 66524279119913) (lf 1026938373388664918) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108003719927611542) (lf 15301738596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249059068) (lf 140749837197368) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404368996933625331722) (lf 139646903238776) (lf 107764756545596) (lf 10404368996933625331722)) (node (lf 140200551866543) (lf 113255738097708) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288199) (lf 963882478497087564) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522869) (lf 7674674273965792755724) (lf 3522869) (lf 3522869))) (node (node (lf 810740302977712260) (lf 1026922976333217820) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352521) (lf 9298086850338686091310) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 9371972926716181774420) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 1044931880506163220) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 792721505414021142) (lf 1335429)) (node (lf 3825541157) (lf 963886874261880860) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1035923579860729902) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 117655798153302) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 11678031918) (lf 1044931881311469600) (lf 24740957921293)) (node (lf 1466419) (lf 98966650683444) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 12483231802) (lf 14430150867) (lf 14430150867)) (node (lf 139654554501334) (lf 1044959918186889238) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 117108257235091) (lf 963883579015348302) (lf 140750106263612) (lf 117108257235091)) (node (lf 105016045559963) (lf 11677319212) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 9371864826031473524794) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 2097251) (lf 3260687) (lf 3260687))) (node (node (lf 10478020865789331144716) (lf 112155286667292) (lf 8560181070686570725444) (lf 10478020865789331144716)) (node (lf 13624729795) (lf 138546787336236) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 1144026463994839116) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342661) (lf 84671925010446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 3375485) (lf 7305739397988488773654) (lf 1155205)) (node (lf 3020251147) (lf 8053800988) (lf 3020251147) (lf 3020251147)) (node (lf 130305886822541) (lf 139650057355316) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 1035953266674679908) (lf 974899) (lf 974899))) (node (node (lf 113810124955787) (lf 98964972961844) (lf 118757993938976) (lf 113810124955787)) (node (lf 31339638464533) (lf 954865386187817018) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 125358150811726) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756268) (lf 1022425978070679588) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 117656670388310) (lf 1441886) (lf 963853893275631750)) (node (lf 33539064504365) (lf 13690830892) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 8412679170193105797178) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845))) (node (node (lf 855771900802154638) (lf 12080021532) (lf 140750776680518) (lf 855771900802154638)) (node (lf 8412634141899923931268) (lf 116559910174766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 113257214591054) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 7231979438893234110478) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726469) (lf 87971265249306) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 98966650126380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 927840486801653812) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056371) (lf 1022425976460066828) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 15436128358) (lf 7674701308757696561188) (lf 11879456911)) (node (lf 134702591025301) (lf 954876381304094798) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 126458199326806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902398014) (lf 114361021259856) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 1035953267681312868) (lf 891813887597920312) (lf 12416393367)) (node (lf 139100906021045) (lf 102262098051116) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 8412643151291691417676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 90169349013516) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 737308) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 9297996778346138517550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 963886876006727764) (lf 1663147) (lf 1663147)) (node (lf 3391835) (lf 792721505279803412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 10604306522) (lf 108861986488346) (lf 1138699)) (node (lf 131403519221903) (lf 954858789118050350) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396576851988690042896) (lf 1135006070466101300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 1044959917650018318) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 17181229094) (lf 10403094675)) (node (lf 101716906541208) (lf 1144031963700510806) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601495457864) (lf 15435956326) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3449251) (lf 15235268670) (lf 3449251) (lf 3449251))) (node (node (lf 102265185853586) (lf 1294364) (lf 118759872987196) (lf 102265185853586)) (node (lf 139650796044446) (lf 1135020364117164076) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 1035940071327088716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 104463000387596) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682362613892) (lf 1144016568389681180) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399367) (lf 963865983809404974) (lf 14027399367) (lf 14027399367)) (node (lf 138554371768524) (lf 116556286525524) (lf 138554371768524) (lf 138554371768524)) (node (lf 3539301) (lf 1153022669609173012) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3506535) (lf 107762072190996) (lf 548869)) (node (lf 10847144904496058220550) (lf 1026932871938015260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 9298122879135705120814) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 1035945568885227606) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 10604306552) (lf 10335535130) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 95668115800110) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 1144013269855240244) (lf 14027448521) (lf 14027448521)) (node (lf 16443416757) (lf 1022425976996937748) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161207443) (lf 954875280114745420) (lf 12349472824) (lf 14161207443)) (node (lf 1531963) (lf 1035953269224816740) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 16912449648) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 124807858077766) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 117658348077084) (lf 1153030369009254462) (lf 18143888236557)) (node (lf 4094107681) (lf 1144030862041055276) (lf 4094107681) (lf 4094107681)) (node (lf 1908841) (lf 8486529206778466173004) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 8560226075896518934540) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3506547) (lf 87970996813846) (lf 1335435)) (node (lf 12416524455) (lf 1135023662652096540) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 102266661453876) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 1035953265466703962) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 95666438078510) (lf 7674692299359418548256) (lf 918813498284261508)) (node (lf 12550840499) (lf 14228373588) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 117661435084876) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 1022425977399590938) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 954862087049461892) (lf 113258624122958) (lf 13154779204) (lf 954862087049461892)) (node (lf 105015911211163) (lf 95665565057068) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576329145188270158) (lf 927843785336537146) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3277077) (lf 7010402336126691033100) (lf 3277077) (lf 3277077))) (node (node (lf 88521357582479) (lf 126450682658844) (lf 13154107460) (lf 88521357582479)) (node (lf 55531042086981) (lf 138546787581996) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542568) (lf 9298113889528636407886) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375437) (lf 7674584203072756809742) (lf 3375437) (lf 3375437)))) (node (node (node (lf 122887) (lf 3506557) (lf 103364159832086) (lf 122887)) (node (lf 11745452195) (lf 125352379449372) (lf 11745452195) (lf 11745452195)) (node (lf 1062962225558880396) (lf 7600977391653600460852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 1135032458745413732) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581174406) (lf 13825531982) (lf 91270471270436) (lf 7600842271574581174406)) (node (lf 93091568025198314593222676) (lf 102265185566778) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098997070630109332) (lf 139651802185806) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141304224719037) (lf 1044959919126413348) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214797335) (lf 117655797940229) (lf 7674692312553558081592) (lf 2214797335)) (node (lf 68723570860061) (lf 15301640236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 1026922976333479994) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 82472767504396) (lf 3326241) (lf 3326241))) (node (node (lf 1297054836503805968) (lf 98962086723612) (lf 140751447769168) (lf 1297054836503805968)) (node (lf 56630687948871) (lf 11677859886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 1026933972255146062) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 108861181181966) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1187973) (lf 125353251864604) (lf 11812421658) (lf 1187973)) (node (lf 11142328850567594852390) (lf 116558836432940) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532684431) (lf 954862084565925940) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1044959917515800588) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 1089656) (lf 17181212708) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1144027565653999694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 15301640282) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887615) (lf 17181311075) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416458905) (lf 1144039658738401380) (lf 12348801080) (lf 12416458905)) (node (lf 16912982196) (lf 963882476215304236) (lf 16912982196) (lf 16912982196)) (node (lf 1892455) (lf 8486457149184428113996) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 891809492638416908) (lf 3457327) (lf 3457327))) (node (node (lf 55528894341157) (lf 16912449564) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 7822347324439237607470) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 116555749474388) (lf 7584194637) (lf 7584194637)) (node (lf 3162463) (lf 87970862596116) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 1153040261795479572) (lf 548875)) (node (lf 1035920284480454790) (lf 1135019264605519900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 95665028546606) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 8486529212276024311894) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 95666437472300) (lf 792724804620042272) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 837768497341087796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 113262180548666) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 1022401787874983958) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 112159112429644) (lf 855787295105073212) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1135033560538775654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 139654889193596) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 124808529166416) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 10604118044) (lf 12751454270) (lf 33537051025421)) (node (lf 175926021652512) (lf 117655797940268) (lf 175926021652512) (lf 175926021652512)) (node (lf 66528037642343) (lf 1035940071998275660) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 9396011020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3408249) (lf 7305658333195195957270) (lf 1597603)) (node (lf 15637749925) (lf 117655261069340) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 117659824472116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792527921232) (lf 126451354222682) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9961448974183116652550) (lf 12080685108) (lf 104464342564896) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 15436333158) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 13691125836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1040507) (lf 16845586458) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 1144027563506122757) (lf 108863463080006) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 963869282075574316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248690337) (lf 7896161328929044070458) (lf 17248690337) (lf 17248690337)) (node (lf 3277079) (lf 639588119208902668) (lf 3277079) (lf 3277079))) (node (node (lf 105014032031895) (lf 139646432804892) (lf 1153049061109858372) (lf 105014032031895)) (node (lf 125907840311491) (lf 810743596478529582) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108407095464) (lf 8486466157483194499150) (lf 128108407095464) (lf 128108407095464)) (node (lf 3490125) (lf 11812323342) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 3408255) (lf 118757322850326) (lf 1171591)) (node (lf 837765199679471754) (lf 1135033558256893980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232238784583) (lf 918833287546896436) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 1135033558257041510) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 14362386518) (lf 11812503588) (lf 2214731791)) (node (lf 103915996995733) (lf 112160789971020) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 126458065109076) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 1022435873809694758) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825410069) (lf 1144031962022789206) (lf 7674701319752812838968) (lf 3825410069)) (node (lf 4094009373) (lf 16912449580) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076773038304280644) (lf 1144016568389943354) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326245) (lf 84671790792716) (lf 3326245) (lf 3326245))) (node (node (lf 2617548835) (lf 1135006070465789980) (lf 140751984640088) (lf 2617548835)) (node (lf 118211393167559) (lf 7527109347266800336942) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 9298194954321929224270) (lf 1958115) (lf 1958115)) (node (lf 3490135) (lf 5903633724897170210836) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 8926461980) (lf 7231952423892539605018) (lf 1253521)) (node (lf 105015240155307) (lf 10604118060) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656526) (lf 963869282344288308) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131061) (lf 1022407284896333838) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 16912449543) (lf 1044931881714122790) (lf 1204243)) (node (lf 1515577) (lf 1135023664934125652) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 16912449626) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118554302) (lf 12348842040) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 50029725442067) (lf 139646903238768) (lf 7674701321951836094524) (lf 50029725442067)) (node (lf 8523341871) (lf 1144026463994478636) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 8412679180088710447180) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 1044931879969292300) (lf 3391797) (lf 3391797))) (node (node (lf 125905424130211) (lf 954865381221548060) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416069) (lf 8486430111093989425198) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 8486529211176512684116) (lf 7315693613) (lf 7315693613)) (node (lf 3342687) (lf 846773496901500948) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 140747421237268) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 113255738097692) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 1026916380069101614) (lf 6107521091) (lf 6107521091)) (node (lf 16040911055) (lf 1035945569556414550) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 8926396460) (lf 936845490254381088) (lf 7453250302387237781643)) (node (lf 11879694480) (lf 963869286907691060) (lf 11879694480) (lf 11879694480)) (node (lf 6107619411) (lf 125356808634426) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 1022435872735952918) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 1135019264605519879) (lf 12617908284) (lf 83418980732527781374738436)) (node (lf 94905178124557991190806554) (lf 138549069316216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002650) (lf 918836586081779770) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 1044959922616074328) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 98959536521244) (lf 7674737355146901635140) (lf 33537050976269)) (node (lf 5033746499) (lf 126450683035692) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 112158240014412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 7674512145478718750734) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3506553) (lf 140749300744214) (lf 172037)) (node (lf 1400875) (lf 125351037190172) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 12080513076) (lf 130306155323589) (lf 130306155323589)) (node (lf 958515) (lf 139646433362010) (lf 958515) (lf 958515))) (node (node (lf 113810124972175) (lf 98964972716084) (lf 114359947362336) (lf 113810124972175)) (node (lf 33538661834773) (lf 17046945918) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530389) (lf 116562057658446) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089211) (lf 16845635616) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 116557158940756) (lf 140751448440912) (lf 118208171548823)) (node (lf 4094124077) (lf 1135006070465789996) (lf 4094124077) (lf 4094124077)) (node (lf 17181573280) (lf 954865383637680186) (lf 17181573280) (lf 17181573280)) (node (lf 3440925) (lf 792714907673067532) (lf 3440925) (lf 3440925))) (node (node (lf 720663361889681550) (lf 95665028186140) (lf 127556637229126) (lf 720663361889681550)) (node (lf 125908377215173) (lf 102266258800686) (lf 125908377215173) (lf 125908377215173)) (node (lf 892971) (lf 9371909873022863589454) (lf 892971) (lf 892971)) (node (lf 3490127) (lf 7674674275065304383502) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204817) (lf 3539327) (lf 17181098006) (lf 204817)) (node (lf 11068532865973856059428) (lf 139646433427484) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644900102929465414) (lf 927840485325258804) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 1022407284762116108) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 15301910628) (lf 6936804524210208047140) (lf 5436088337)) (node (lf 134702859493557) (lf 112160790216780) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 139652204838996) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 124807187660860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5973155865) (lf 8926462042) (lf 7674737348549831868472) (lf 5973155865)) (node (lf 68723570810925) (lf 954865381221548076) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644037) (lf 1135009369001230394) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 7674566187574735667212) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 13825064988) (lf 17181769832) (lf 11208532131)) (node (lf 127008023044291) (lf 8412553062806469427246) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 1144027563506466894) (lf 1859787) (lf 1859787)) (node (lf 3293529) (lf 5903651739295679725588) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646745) (lf 113260301967438) (lf 103364428267546) (lf 1646745)) (node (lf 131403519221927) (lf 810743601041932334) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 1026919677798596660) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564565) (lf 1022431474152505358) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 918836583665713157) (lf 891803991993270310) (lf 1812127763)) (node (lf 8120639529) (lf 1035945572643422294) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 15301804132) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1022435875286089788) (lf 3162371) (lf 3162371))) (node (node (lf 102815008776339) (lf 10603560988) (lf 108864268189756) (lf 102815008776339)) (node (lf 140200551866527) (lf 1035941170838618156) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288167) (lf 9298122895628379537484) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178809) (lf 101164465455116) (lf 3178809) (lf 3178809))) (node (node (lf 1026913085091496068) (lf 102262098051100) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 9371873826633658515502) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 1035944470044786772) (lf 16980484325) (lf 16980484325)) (node (lf 3424613) (lf 140749300727828) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 6789122477532624715798) (lf 1597573)) (node (lf 7046766629) (lf 116554273030172) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 9298194936729743179822) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 1135024762163953750) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217707533) (lf 927837189676056622) (lf 140749300826144) (lf 42334217707533)) (node (lf 3959857203) (lf 1144013272002838580) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 138550948364346) (lf 14295916739) (lf 14295916739)) (node (lf 66528440295481) (lf 1022407285701640218) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 117110136283283) (lf 113258623877198) (lf 12752126014) (lf 117110136283283)) (node (lf 103916399648939) (lf 918829986595848236) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909938767) (lf 7822347331036307374138) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 2097379) (lf 3326223) (lf 3326223))) (node (node (lf 10478020867438799912972) (lf 113254932512796) (lf 7969930296323065118788) (lf 10478020867438799912972)) (node (lf 14161600707) (lf 139646433181740) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 8412670173988967317582) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 792721504877150222) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1220741) (lf 3391869) (lf 7969822184643240591382) (lf 1220741)) (node (lf 3154468899) (lf 138546787336220) (lf 3154468899) (lf 3154468899)) (node (lf 1062963875027697860) (lf 7527109350565335220276) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811091) (lf 9298194966416557129828) (lf 811091) (lf 811091))) (node (node (lf 113811198828687) (lf 12483338298) (lf 10738188320) (lf 113811198828687)) (node (lf 33538661720085) (lf 963872585442574394) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 126457662455886) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347516) (lf 936838889090973732) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191877664902) (lf 1026938371710943318) (lf 15570698344) (lf 963857191877664902)) (node (lf 33539064504349) (lf 13825065004) (lf 33539064504349) (lf 33539064504349)) (node (lf 843875) (lf 963872582355566650) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 81373255860236) (lf 3178785) (lf 3178785))) (node (node (lf 855771350710796430) (lf 837768490630152220) (lf 8560262142076933308496) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 117659421818926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811083) (lf 113257751461966) (lf 811083) (lf 811083)) (node (lf 3260753) (lf 104463134605326) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 2953019399) (lf 90170288537626) (lf 1187975)) (node (lf 11068532865973856010252) (lf 1294380) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 131405666967751) (lf 927840487338524724) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 1022431474018287628) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 15435874311) (lf 107763145932836) (lf 14026940559)) (node (lf 103915996881045) (lf 963883580558852174) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 14362214486) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544365527102) (lf 124809066709080) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 125353251962980) (lf 114361557975096) (lf 14563877015)) (node (lf 12685099188) (lf 102262634922028) (lf 12685099188) (lf 12685099188)) (node (lf 9003074085041039229092) (lf 927853681478058060) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 91268860657676) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 15301640220) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 9371783754641110941742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 963886876543598676) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440987) (lf 6789122476433113088020) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1006739467) (lf 126454441500774) (lf 114359544709146) (lf 1006739467)) (node (lf 105015105904783) (lf 963865988372807726) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226540187664) (lf 1144013269855060020) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549845) (lf 1022401787740766228) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 102263507779642) (lf 846777896827060280) (lf 12013707411)) (node (lf 12416614568) (lf 125354929586266) (lf 12416614568) (lf 12416614568)) (node (lf 12691760790363645214744) (lf 15436021862) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 15235317828) (lf 3514795) (lf 3514795))) (node (node (lf 102265185853578) (lf 102265185058844) (lf 12617236540) (lf 102265185853578)) (node (lf 139650795946142) (lf 1144027563506122796) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394278) (lf 112157702963276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 855760901323079692) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 927853678659469340) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8412679163596036030510) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 1135023662652325972) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 7010609506107596963860) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 108861583835156) (lf 90119)) (node (lf 127005338427555) (lf 1035940071326973980) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 9371909855430677545006) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 117655261102166) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 138549069406332) (lf 127553684439066) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1135002774213197870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 1135006070466347060) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 1022431474555158548) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 963882479369502796) (lf 101166881685560) (lf 12013756563)) (node (lf 33539064487963) (lf 125354929684580) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384969) (lf 17046683760) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 1044959921408114758) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477275) (lf 10603937820) (lf 114361960628286) (lf 33537319477275)) (node (lf 175926021685304) (lf 117653784674348) (lf 175926021685304) (lf 175926021685304)) (node (lf 62129454243941) (lf 1026932872743518284) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 1153035863212032012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3539315) (lf 6789140491931134230550) (lf 1597579)) (node (lf 15637749927) (lf 1144030862041055260) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662171752) (lf 125351842578522) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112159649513604) (lf 95665565057031) (lf 103364830920736) (lf 112159649513604)) (node (lf 12148170915) (lf 14362591318) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 13690945612) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 1022431474957811738) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 954862087250813060) (lf 113257751363591) (lf 140750643134532) (lf 954862087250813060)) (node (lf 9224227824150620029098) (lf 12080021548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248755921) (lf 927843785873408058) (lf 17248755921) (lf 17248755921)) (node (lf 3162391) (lf 7305550241306580729868) (lf 3162391) (lf 3162391))) (node (node (lf 105014166282391) (lf 7516553244) (lf 127556503011396) (lf 105014166282391)) (node (lf 97926090784102505085681668) (lf 139646433427500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 9371900865823608832078) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391821) (lf 7305658328797149446158) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 3539325) (lf 104463671476246) (lf 188423)) (node (lf 12550791339) (lf 1144039658134208540) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027648652) (lf 7896125296833490157620) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056437) (lf 1144039658134372452) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574514024582) (lf 14227767301) (lf 828759099465728036) (lf 7600842271574514024582)) (node (lf 101716973740197) (lf 1135009371282964538) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 117661971955796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224653501) (lf 124806382272550) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410071) (lf 117656670634070) (lf 103366441533496) (lf 3825410071)) (node (lf 4094074925) (lf 15435874348) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 102262098313274) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 5903651734897633214476) (lf 3178789) (lf 3178789))) (node (node (lf 10805829785) (lf 1026919677798285340) (lf 14496284760) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 11677925422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 1026933972792016974) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 114358739402766) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253509) (lf 125353386082332) (lf 96767358779418) (lf 1253509)) (node (lf 11142328842320922066958) (lf 117658348077100) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071971074416656582) (lf 954862085102796852) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389599349) (lf 1022398488803180558) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027071633) (lf 983047) (lf 140748494979108) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1026937273877037140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 15435874394) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619886) (lf 972878681226281016) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14563942553) (lf 126452763590758) (lf 127555697705016) (lf 14563942553)) (node (lf 1564735) (lf 112157702848556) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 954875279242330188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162419) (lf 936845488912203788) (lf 3162419) (lf 3162419))) (node (node (lf 88253503491431971867082756) (lf 17046683676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 7896134300734210031662) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 116556286345300) (lf 7584194605) (lf 7584194605)) (node (lf 3244383) (lf 7231862348601457147924) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 9932881940) (lf 286739)) (node (lf 1035923583082487942) (lf 1144026463994478620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 95665565417518) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 1026938370301657174) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 1089580) (lf 91270202834976) (lf 13624270987)) (node (lf 97318457376912) (lf 918833290633904180) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728595) (lf 116560715481146) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 1022408384944848918) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 112159112495180) (lf 882808892869345340) (lf 46732801122323)) (node (lf 94905178124558541550665754) (lf 10604183664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 977398781112287384) (lf 7896125300132025040954) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195149) (lf 1044959922079203408) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 10604183580) (lf 127556100358206) (lf 18143888187405)) (node (lf 175925887434784) (lf 1135024762163740716) (lf 175925887434784) (lf 175925887434784)) (node (lf 62129454243913) (lf 1035940072535146572) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 127552744914956) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 91269531746326) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 117655797940252) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 12080332852) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 126451891093594) (lf 974965) (lf 974965))) (node (node (lf 9961593089371192508422) (lf 918833285130780679) (lf 7674728328156437577760) (lf 9961593089371192508422)) (node (lf 837768498751226002) (lf 1294448) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308436063486623764) (lf 13691191372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007707) (lf 1044959918455324698) (lf 1007707) (lf 1007707))) (node (node (lf 1252047977019793414) (lf 1144027563976278094) (lf 140750777352262) (lf 1252047977019793414)) (node (lf 9224227823600260169882) (lf 98962086723628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181638864) (lf 954865381624414266) (lf 17181638864) (lf 17181638864)) (node (lf 3293463) (lf 5682263784414951669772) (lf 3293463) (lf 3293463))) (node (node (lf 105014032031887) (lf 11677319196) (lf 114362497499206) (lf 105014032031887)) (node (lf 125908377182403) (lf 8412526041208705155118) (lf 125908377182403) (lf 125908377182403)) (node (lf 909421) (lf 963883577471844430) (lf 909421) (lf 909421)) (node (lf 3408207) (lf 96766553473038) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1237127) (lf 3441023) (lf 8560262110191096102934) (lf 1237127)) (node (lf 24741897609229) (lf 8053981212) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 9371864822732938641460) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 1144040757646000230) (lf 2056439) (lf 2056439))) (node (node (lf 5435957263) (lf 737285) (lf 96768029868068) (lf 5435957263)) (node (lf 99517816152213) (lf 1026932875830526028) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 14227996756) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153060609606910140) (lf 15235072038) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893717) (lf 125353251864666) (lf 104465953177656) (lf 5972893717)) (node (lf 8389107757) (lf 17046683692) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076773038304280612) (lf 9371972912422530613306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 792721504742932492) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 1144013269854748700) (lf 1153049062452035672) (lf 2885984291)) (node (lf 127007486189767) (lf 7822257252446690033710) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056431) (lf 1135020364117442638) (lf 2056431) (lf 2056431)) (node (lf 3178841) (lf 6789077440436839301140) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 1294469) (lf 101165404979226) (lf 1384593)) (node (lf 97318524510351) (lf 10604183596) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416623758) (lf 8486466143189543338036) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 124806382075918) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 17046683653) (lf 101166210285606) (lf 1543675923)) (node (lf 3825639449) (lf 1144030864188883028) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 17046683738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 15235219512) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50031738724379) (lf 138546787581957) (lf 104466221613116) (lf 50031738724379)) (node (lf 69823216705583) (lf 954876376337989676) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805726957799) (lf 8486466156383682871372) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424565) (lf 140749300662284) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 963872580610506780) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 927837188266770478) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1026937270790029396) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 936845489449074708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 5903651740395191353366) (lf 1138821)) (node (lf 3825541159) (lf 113257214492700) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 1026916380605972526) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 1035945570093285462) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 8926461996) (lf 11812470816) (lf 1155085)) (node (lf 97318457376912) (lf 1026919681690992692) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586627) (lf 126456320278586) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 15234940950) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 954876379626373198) (lf 103365904941116) (lf 83418980840614172431630340)) (node (lf 105016045559987) (lf 139648580960376) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844702937114) (lf 918836586618650682) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 1859678) (lf 3211535) (lf 3211535))) (node (node (lf 10478020867438799962132) (lf 360476) (lf 108864805060676) (lf 10478020867438799962132)) (node (lf 13356277955) (lf 7516930092) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 1144026463994773580) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227973) (lf 81373390077966) (lf 3227973) (lf 3227973)))) (node (node (node (lf 303109) (lf 3187075) (lf 6936804516513626652694) (lf 303109)) (node (lf 3154485291) (lf 126450683035676) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 12080578612) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 138546787582042) (lf 974947) (lf 974947))) (node (node (lf 113811198713999) (lf 1026919680013271092) (lf 936836689732173856) (lf 113811198713999)) (node (lf 29140480991253) (lf 918836589168787514) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 117661569302606) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 1022408385884373028) (lf 2056379) (lf 2056379))) (node (node (lf 118208171532435) (lf 116557159006292) (lf 14496956504) (lf 118208171532435)) (node (lf 4094124061) (lf 1144013269854748716) (lf 4094124061) (lf 4094124061)) (node (lf 140751985574048) (lf 9371900854828492554298) (lf 140751985574048) (lf 140751985574048)) (node (lf 3473693) (lf 6936642381429482881036) (lf 3473693) (lf 3473693))) (node (node (lf 855771900802187414) (lf 95665565057052) (lf 17181491270) (lf 855771900802187414)) (node (lf 125908377247941) (lf 112161863598126) (lf 125908377247941) (lf 125908377247941)) (node (lf 909411) (lf 1026933971449757774) (lf 909411) (lf 909411)) (node (lf 3178833) (lf 101164599672846) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335889) (lf 113258757996549) (lf 1153049058022850582) (lf 335889)) (node (lf 11068532857727317475340) (lf 1144052852273938460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644899552838074382) (lf 8412643138097551884340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056419) (lf 1022408384273760268) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 15301640199) (lf 101166076067876) (lf 9731956877)) (node (lf 101716973625493) (lf 1135019266887614540) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 14362034262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 108863463120966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 139646433181703) (lf 7969885253729721565240) (lf 10268893333)) (node (lf 68723570810909) (lf 963872580610506796) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474179749) (lf 1144016568390189114) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 87970325725196) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 14227767324) (lf 140753058463838) (lf 11476967587)) (node (lf 127008023109831) (lf 837765195719196718) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 8412679184486756958292) (lf 1859755) (lf 1859755)) (node (lf 3342681) (lf 6936669407425293664276) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646761) (lf 116558836834388) (lf 104463939911706) (lf 1646761)) (node (lf 105015240155279) (lf 11678236718) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 98963563429940) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852564533) (lf 1022435872199081998) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422773267) (lf 918836583665713159) (lf 114360350015526) (lf 3422773267)) (node (lf 8120639513) (lf 117658348290134) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882133) (lf 138553766936676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 15235252284) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776331) (lf 95668115193884) (lf 891816086621175868) (lf 102815008776331)) (node (lf 140200551768223) (lf 113257214492716) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 9371909871923351961676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 7010609501709550452748) (lf 3277113) (lf 3277113))) (node (node (lf 8412526037914533249156) (lf 102262634922012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 954858786031042606) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 1035944470581657684) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 6936804515414115024916) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 6936696430122569564182) (lf 1138823)) (node (lf 7046897705) (lf 1026937269984591900) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 95665565597742) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712428351662) (lf 1144031961552912470) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42334217805837) (lf 1026916381478387758) (lf 7674674284960909033504) (lf 42334217805837)) (node (lf 3959840803) (lf 12483543098) (lf 3959840803) (lf 3959840803)) (node (lf 14295916691) (lf 139650460008506) (lf 14295916691) (lf 14295916691)) (node (lf 66528440164409) (lf 1022408385213284378) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 117110136316053) (lf 1026933973664432206) (lf 104465416568894) (lf 117110136316053)) (node (lf 103916399648923) (lf 954858784151683116) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 7896134307331279798330) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 2097403) (lf 3178773) (lf 3178773))) (node (node (lf 88521357615255) (lf 116553870049308) (lf 936856480941473860) (lf 88521357615255)) (node (lf 14161633475) (lf 125351842578476) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 8486457150283939741774) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 6789122473134578204686) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1351813) (lf 3416479) (lf 101165136543766) (lf 1351813)) (node (lf 3959808043) (lf 139646433181724) (lf 3959808043) (lf 3959808043)) (node (lf 936861435992506508) (lf 7822257255745224917044) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 9371981942711529554020) (lf 811059) (lf 811059))) (node (node (lf 6420178585566483398790) (lf 12482723847) (lf 127554087092256) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 102265185321018) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 13825343566) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756220) (lf 1022431475628900388) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963857191810515078) (lf 1035945568885194759) (lf 2097328) (lf 963857191810515078)) (node (lf 68723570860085) (lf 14227767340) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 963872582892437562) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 5903633720499123699724) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 918833285130780700) (lf 13959413840) (lf 1318945)) (node (lf 8412670172895966150788) (lf 11677679662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811051) (lf 1135020364117262414) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 7305793436785970806798) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 1089564) (lf 91269800181786) (lf 1253511)) (node (lf 1433647) (lf 102265185058860) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 9371873829932193398836) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 1022435872064864268) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1089648) (lf 114360215797796) (lf 10805715085)) (node (lf 134702859460757) (lf 113260301598798) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 14362280022) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457101795695841518534718) (lf 1441891) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780629) (lf 125353252028516) (lf 936849883871707192) (lf 10805780629)) (node (lf 138551150198964) (lf 1135009369000722476) (lf 138551150198964) (lf 138551150198964)) (node (lf 8707908163813707907236) (lf 9298086866831360507980) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506477) (lf 828759097855115276) (lf 3506477) (lf 3506477))) (node (node (lf 12013887651) (lf 15435874332) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 7822338317239982850094) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 9298122900026426048596) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 6936696429023057936404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1812045835) (lf 10604290160) (lf 1153035864151556122) (lf 1812045835)) (node (lf 105015105872015) (lf 95668115554350) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 1026919679140855860) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549813) (lf 1022407285298987028) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 102263642062906) (lf 855785096081817656) (lf 14161191059)) (node (lf 12416614552) (lf 10604118106) (lf 12416614552) (lf 12416614552)) (node (lf 12691900403601495457816) (lf 138553901154406) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3547567) (lf 1022431477910601798) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 112160789856284) (lf 127555966140476) (lf 102264984453258)) (node (lf 4228358201) (lf 116554273030188) (lf 4228358201) (lf 4228358201)) (node (lf 8781695141208057757862) (lf 112158239834188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 107761535320076) (lf 3440955) (lf 3440955))) (node (node (lf 56628003266595) (lf 954875276826345500) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012103) (lf 8486466139891008454702) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 1144030862041284692) (lf 7584211047) (lf 7584211047)) (node (lf 3408231) (lf 103364025614356) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p34268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc615f87f710321dc23adc6770a7617b411b83470a9e09543fa88310eb54c4e3b287808df71bec321476390961d8a768c2151da14c4690687888e2b20643fb40af808a20dc38a80aea61f0114057530d8c0e15a2383c8290e0e016a3a2c7bf038a1e1c3a252ed88fa4bb402d474980b61d240f3530b8cde17a429d82e705ca078c198854f0d7a4c263fa883110811f3e3e78727906e1c9a983c8030fbd208641f88210c854be60e292f90e551c8641c8720a60b03bc096523982ba04e2387d2390e1d4c0e1ee8470a6030d241a68b34a5ff19dc411c8311046190a3b6c83f0ed91f4641487d0a5fb1cf497dc8370e294be64148740a5cb4be49728e0aa5f3147c2918dbea5ef0dac64e52f590721c3a979c16701ca01e2978c51f0a4236aa3a4c7490e094bbe281870980b61c243e952ed8e0e20a43dd52eb809a0a324b2c96312ca01e2974c0dd00f14b9e8ef83868fc305a403c417d8d22147c24a85150fc21fbc3c18853062216ec36f417b82fa008c0bd52e58a4236ca26cc14702aa1362971d1e30ce216cc35d44cb86221e1428d44c38986192c26552e1873a0e5c26052df8be20d3c3605291855a0aac93e52638d6a186c94847858f0a1e4c3f152498d6649223e5c8310f95201e2e1862524c6201a3d7c60308ea170c3d784548f6b1fbc3da52dda356152c87351e78c02147c34891e6a5b703a403c43538d6205bc1a952d98f261e12401c81910054b5e2e485c508ce149c275484990921dec36cc6ad0db218ec18652d5a41a20ea969c5e70c51494629e9250a5a31a3c30386d6a59f036c06052cd878a15a2965c5870c4d4b262d292c7845e0c0a962c09f074a10b2961c34f07154b0620b843ca57f101403c52078d6e1b34367864d240d4af6384805a901308b42d547af901220fc3d747798fd61de295dc49509b14aa628292a8a5731adc1b986ec8e031c043ab524ba4961b5a95bc6010dad202e40585c2907b1a5c37346f98df220f295ac09f1f194ace23a8628a4971abc424884d0e021be441d87db249616cc36052618d5e10442f79260a563091c2ee52af8d6e091c1b9861b0dde195419752ad817a11b2955c3b708794aa624d84eca54f193433084c4a54b1adc12383730c360c9c32a86eea5470bb41c747d990961f6236ec6ad0db9480e35b9202a54320f441f878a827f040409f529f8cfa131294ec49d093e00ba278c6b706ea1bba14ac231051d0a4614a806f052113ae278865309d54a6e20f841d005d4a6635686bb252f495494ac6ad0d1e181c36c456d8a7a15b2949c5430c2a0f5c34c8582a5230dcc374528f844e08842ae528d8a86151c10551e7a3ce1b5a945c701100e170a944c5c31076212c40346fd8dfa1f82943c50d00f14a162f792838a421ab494086bb10761c043ec884923fd4a0629084130c1a1ab431786330dae482c289527f907e1f6a93ec41b083200ba93dc6d72417482c3ed5279805605e293bc66324eb024c1cf8109005d49ce2a28547005d49c634885230dad1eae40c87aaa4df17e4367442b8bce11d4207809f085549b6239846ca4d7189c934c83d107e204a933d1dd102149962f392530c4e1d8c931c84b1021498642686f90fb62124380883b0d7618cc289525f8c02497635686d8a4b7150433d85f50ab9496605e824706e20a2292bc247051149569208848900320c44005253846e099217fc2ff0b8549461e2856ca49f11cc314524d8b861f7c40c880aa4971abc28986330d7d491e2e685c5248d1b5e35686d6a49319f436452478cf61572922c51308561f6442587a4a4871f64920c84b10751d9640c8764a47f01441048617242d1c264078708a47b0e5c1ed42eb807e08840ea81f685c30b8432682eaa4771c8491cc8390e7d48de07f80fd0cc548d61528326a4670fec22e848ca463195433084e8a45f424410f909aa45b00f40b080788af3150c2bc85dca17307540fa50b180a60e6c20b83d8a15f42bc85883ed217142be1fa83f1215d48ae1fc83fb087948a60b4840b2445489e30a9225882e1772911c051044a01e2910c0fb0241487e07d8161024148760b281caa437014c1ff8078a433150c35a86950cc5028e01d80a28e9320e43a4521580a2485290bc22100a207541065215841a006c03c4489891201e2361c70110761b0a1a9c3130c82146212dc1e506a6096a909c6b30bea19ec3655211881201e23d4c7a90d8620ec380877b103e0c342df86428f5316c42da8643061a1bee41188310efd096e1d28675013e14ec2a887f50df61d6c3d4825b0b8210b2907c61d08e14836425877aa4171be4426520987a600ba12dc5f304b547c629d86770bda47c2903c5cb064d481615282e88ab715042ad520386520cac32685cb0da1480639588290e3147fe356860d08261b5c31c85128f2321541c586ff8dfe1e428fec6c10b6a0c328fdc3ad005d47e62a083b70ac547de33985f106aa1af28f7c30f0c6a47ba8fac84d0efb20fc3be425b813e096a8f9c29d061947c60f28550a3df0c442da86bca3db10142d551eb8d5a1f643ed87010df220ec42686bb0b5e1b5a8f4c715106e1eda8f3c5c3109a0bfe41f880885fb0bfc03982fca3cb19b417886a6a3c71abc2498512a3c3183c1b683870db2477e3c491dd909621228edc67d0da147661a6809f0331169603680730531168e2d180770b49) (ReplayFast.packedGroup 6 0x4e3e41386a3271b1ef441543b38bee0ecc2ad538b848e0a329c4c2ed05c54d862fa9360a5c70e949715387811602fa9c2c6f910594e0e1158300a59b4b3401583daa70319a42c486a4a6ff08cc2d5537d8fd61f729bdc28905160914106537989ae1f2c3ee537782c204829bac247064d4dce04580c6a6e348dc090536f8b1249162f59244a5c74b8c8f1536d890214d29b5d2430d794da62f886bca6cf0e948d44831a4fe1be44185365825a1c9c37b53638d02156a9b0c67b0ab54d7e1db849b0a0a1a04260535d89024d6e20b92ab8bee4aaa967c08b259d4d6604580c0a6af120420b8466a6ab19a42c4854ca6a7186c41e53518c361bb29a7c54d269b12b43e387f8a69717bc35d53498bee1a041db855aa68b08fc9a253478bea4922986c5ef261a490c35d5345868a1af49a1d2d506214d0606e80c4a67f1ecc3ef533d8bf21b2a99cc61910794cc62fc86c8a61b1254985c4110a254c161e18568a607104c28952e3895a4b7e3e187dca59b13ac27484a3027149161d2854ca48308c42d551ff8c321b9a3d8c7b10f96135a8fec0db018947ce11b87f488d3174423451ef872e0f7237ac6f50ded479e27b86a2a3c710448f151e18d564c2a265c6b109953d2e35691e68f5f103c3d7484b8d5e49123d4c6ab0f5120fe35591fc9073013499c4837803e4c0a1a9c41106a505f6358817c90631aac971482f8d5647ba414c6ad23c1209e34992cc904b14848ff481f8a7a4cc240cc1911e95205e35891f2901f011c982480d8a7a4c32405c6ad24811ff635592de8fe7181492943118d620c422a6c53b0a9915a629e856883d300dc0f441e7806e079a1d4c03907510e9e01c83a6814300cc050412d808e04b2098c047026104be023812e8257011c0954117806a045a056c045015902c602280b084070124101420580920812100c0490401046601a8118822b00d408a43c980960f221e3c04b078d0f2e02583ca8db71ab436d456b8a7a15aa3acc83f0eb11e9e41f87a68f8320fc3e047ef907e1fca3b3c84b0ecd1ef642587fc8f33203c3cc4753901e1d4a389c80f0e251c6e407871a8f43203c3de479f901e1e8200ac82900291e5e41487968ea320a43a8472b90521caa391c8290e451e4e414879e8ee71e4c3b947618f261d8239dc7930e751f363f787cc8f8f1fbc3e347ad8fde1eb239cc7ef0e711fd640c880a8fdb206440b47eb906220ba3b7c8310edd1f0e41887c28fcb20c43fa47878f0e1fb23cdc7870f351f5e3c387d68f7f1e1c3df47a38f0e1e8a385c7eb0e151d563f587548e971fac3a5479590721e52386c8370e191bd641b86f48ed720dc3f2474f906e1d3a321c8270c851da641286428ecf207c32145c3901a170a151c76905451c363b382a28e171dac151405b8e1a016a382c70b00b51c0e382805a8def1c0c02d40158dee00523edc84d107e1f6c28d430d8d620c3218ac6b106290c3e358830e86271ac418946bb8d561aea360c6ab0d811b7e35686de8a2f1abc28b451b8d5e146a289c6af0a25145635785148a331abc28c454f8a76153a2a8c53b0aa1096e2f9825aa65b014c996532b809a4caa91cc04f24714b3e02692cea573186c95c483d8d6a20f291fc221247d4cee07080a2a3b71acc8ed528f8a824a3a91ec0532479496630e9258827f013c09f526f8d6649ba938c60d24e148d635b9234a173088485c521f807a487a910c03d24410826028820884170144105420d80a20832108c05104210f7602983dc87c3014c1f043db80a60f6a1ecc05307b10f7e02983de8dd71ad437546e98d6a1ba2376c6b50dd91b9e35a86e68ddf1ad4377420f80a2083a0fac03f03e90cbe35b832e8d9b1acc36640a78076029a0f0c54703c10e862a283a0824b00f40924123807a048a090c03d0241030e02680c2818f013406345838a86160a09dc04f027504f6027813c818b013406240bf809a02fa060c04d0181029601d80a4815300ec0544139809e04e2093c03d024d15762a0855c8ac315042b045818a8616022bfc5430afd15f62a1857c8af7150c2bd41f3807e07ca0fdc03f03f507de01f81f683f300fc0fc43bb80820eea1dcc04107710efe02083be877b01041de43c180820f02193c6b7064d0ca635b832886571adc195432d8d6e0cb28fbc6ab23ed157e2a0855e8ac715042b146d18d661b42367c6b30d9d1b2e35986ca8d931acc364532f809a4cba946c05125191bd637a8014a67302fc046808f0bb94cde41586a2a02f0f742a2839d0cc53cfe79f8fcd0312405a99ac5d70496092433193338942128c01740958bae175404a9272a2eb00ac0118420a1e345d42b390f0a663181c2b5532f81ba116c995532d88b20e6c1ed532b811e0302143c04d00a20a1a994c5ed03ca0952993c05309d54c960d48536a607009c20f9302a6473dec801818f21594c8620f80bb01294c7e0c1818f1e994c760b482faa637105c2365319a01e063c7c65317803e00840bc4f7fa00a41e40c48f7e8d871aac3614849a3ba1fc23bdc6ab10911c06380877aa62b19bc2f486bd8d561af23aec8190eb94a5e20991e2a3bf477c1c446bf8d561afa8f9c23f23e5490624a851f0a29212635e924110911ece40c87b2a0b3147c36b4f519e963d440c490589e97060c0c78f4a8d871b0c3bd47f78d564a5c35e44dd89ba198a3adc1e50eb5)) (q (ReplayFast.packedGroup 6 0x142429b55578d4212b2aaad28b0ead15362a684292aa71eb43fc5551845a07eaaa7c60106d652d2988d311070d206e3d6881aaa9b08e418649938472264aaa5c5850c4d55262c29348aa8f1bc4924554584660c02a91c6010d121654a91925ca7871984a8493c306594b0624092c0a713214442787150fd6153c35281e32711550e32a82e2aa5f54bc428554185ba130aa9fc79124b954f6152920505c60584091553b8bc64f923f7c7ef10255296a52884eaa7316542a795350d4954de2ca854caa6b1fbc4165533a3ba4972a98c761103954be3f68626aa5b477436b552b8ce60cfc35e55298ace4752a93c3b70991549619c86c0a84b1adca125523a4ce1892a90c6710d7504ce0148023026651faa8fd2372a0d51861ee83d921625182a8ec13b2a3704140818662aa33020c06b80a2aa2f0f1c3d1c7a30e39545630b8284aa2700a40d293daaa2303640d081caaa07540c37b550f895654360778116aa1717142e88440888f111c2e4843e8e8b03543a2847aaa130aac124832caa0f057c091550581aa1d040e25225877a0ee42fb9224aa071c9c09555018066034c37b54ff8aa610d41dd54fd81a200cc02380ef0e061c84a7c54fb8b96176c22154f9831e0452a7bc0f103060452237c7a30e6111a6234846ea9eb184c377474786da0da464f420384061d1aa79c297227d5136039944c801f04ac0078200a9e308bc2d28300a9df0ffc1ef531b8c324c6aa76c6450ca61312a75c61b06ee1bb2a74c5c50ba2110aa73c5871c2d539620585aaa9c705a418054e18e4e203a057c081015d52b62f194aca9bf0fac38354dd80ee0a5aa6dc5e329b319cc1a586bca9af0fd4132826b047a090406786f4886310c421c85dca9ab10e424654d3843600dc02381472579015e269812c80ab015402b86a105f1534625984b90cc5080e3a78202a99f041c33154cd81de04520ecc1d903ed532e1678120a993088410445578aae16b2a63c45f07bd5316270813aa98703ec09154c18aee16aaa5fc085014952f60488178a9770734102471780fa4c3c05092f50e2d52e604180d701811b668ee920d0db152de3c587890efa477436c54b58d6252cc3fa878110a21b62a59c6370c7e52c692e94afa3ea0c32904d33328fe13a409b9208a95b49ac35d54ab845607d295fc041257d004695e805b0e5a1e8c0968011078d52a61f980d525d92cd619a8b34a94f0de405e837aa94b1fac35253b98a3e4ee2a51c6750cee19a463354a18b5e4972a4fc68d19c152763b3882aa9374c242a654998c760c32a4bc0cd212952560b082d30605524e040930e9f3b03540678f9ca9231cac0954fe7806a00e401b8fe6a91f0fcc787548d82c20ba2a45cf011d9a159c78a548980ea01dc180547b80de51eaa43c06f00da0c0aa42c495092237aaa41d483191219e470154838cd619b463554818a4a1e1c398547fa66613b2a3ec6550cc213b2a3dc06d060151e611f8268a3df0fe48f754778fd6213aa3ac333068e0d244cc5473804e028aa38c34f06720d2c594546f8be21b02a36c163024d51ae92a86c0833b027c0ce5469a4aa1afaa33c0df015104f60ac813ca8cb036406254638e421ca2a30c6150bb9517e0428178a8bb022c0bc545b8cfe0d6c15286cb28b3172c196545782260b02a2ad4431af9514e10e92bca8a3199c35f54278bd6509a389c7130e49513e14e8333061d51360368296a897091c197442d882210b2a24c34918c9511e34486daa88b07f413554438bde1b02a20c5d3065d50fe3428662a87b027c216543b8c2a1a641eb857aa873102c2d6543782262942a1ac1e50cee153aa19c33f102d50c633886bea85f19fc365542d8d16208aa15c1e5057d2d9e2f78b66973f17a42f88b9ea853186c1b986eea84f0e942a85425854a4cd491a542384520a5aa10c31f0cc5507e35d92550db54fce37586ed0caa4fcaa0ec481277b105c30a93bca83717dca0cc6830ab5505e2de8512a82b183c60c5413868a05f60b7817ca823199c35d540f89ee12b2a06c5f106b20952a05c15702712d9e2f88b66a8130a9419451f38c2247caa03c24b065550162c2857ca8070d5c33986bea8031fac35353ff8e0e1c629fec4950926376a9fdc15d02794fe62fb81f4a7ef089410753f58b0a15729f9c5d3064d4fc634083f907754fbe26284c30d020eea9f6c49b09894fae9218516a7d3059418053e7875613029f2c3510d814f8e15282e4a7c30c6c0bd53df99ba4f7634b86eea7b7056409c539389224e4a9ecc7210e054f5e2fb83bca7ab16cc35d53d386b61b429e8c335279f08e418853cd8c3a17729e5c7eb0efd4f261528662a7731a249dc53c78bd219bc35d53c584924f0e125929ca783021c05153bf892620c29dec3d708cd4eee34a86130dcd4ee633391eaa76717c41a786bca3d747ac28985b30b721aec92a86d6906319c441891eb0a2621349d953b78f261eea9dad1dd0a264ece2dc86d6a76316141e1857aa75f161427a86a2a75b495435e53ab8bf617729d4c39707b14e9e35e92d5061d1f161d284ad08521eac3e253a5a72a20b2971c669092a13dc97153a38c261a541fe840b0af54e863ee8512a73f184c34a85830af6089c2d6539d893613029cdc3bb09814e661138208a72f0b240905395a4fe144a3cdc3a70f36016a9c9c4f709ad4e462fa867b0d91) (q (ReplayFast.packedGroup 6 0x2442ee569f81261082b30c0e32cc14a3e947820cad3b0a9c017569b846216b2b4cc0e9091953260ea94c8a7e353b426284c327e213bab4bc5ef082210a29e4c6b727915a5615382a925355a4e9d99691a4d218a2b47c5450a86197432884e92d1b0fec1ed568b95f62b9428e8b02ad13057c0e55687898613043429220acb3524c07a965885174bec393930f001604aa141c28b0ba60a0ab42c60504d15a0e30c861b0c262fb2b40c53d0bfe4a2aad7c5f52b5d59fe91a867f2cfb172c36853d7a7ae110a21fc43f088617dcad3567b8a8a15041de567981b24d62b3bc0df2c694e3e34984f7271d56263339588aceb028c2235673a3ba49c2768c0ef1da153360a194ccacdf4af43e98500a16311a48f7964d216218542365627877259341cc8466ac0f0be4b03812aa99f0f64b1383dc82130424a67407d80fa59bab38c5a323f317dc8fc566f81960282b36c5f70ab9591e2269646acd701cc03781caacd30734100566780720fb495e561d81025872a81c03301aa0514a81470f8e1e0282b32c73f0389598e1fd845f07b1598621b80a4acbf4ffca495503808e540ab2ed2bd2cb71d0c0e25659a40204aab2bc023014559561ff83dcaca705a4205850eaca3037c052564f81be028ab26c39707f20ee2b25c07f0141592634b9616ac8f0f9c1e352f9828a4be40965645846601e2b03c7790e5d3b460a196071da1590e03e80cb261d59061fe83d8ac7f040409d563b810658eab1ec3ed084e063c50187450a3a2802b1dc0d7014958e6116921a911703e409d48899116222403c56378c321bb2b1ac0850145537e02594deac6700640108078ac63005c00f807885b348dc09142c785b20b1c331562f87ce113423d562d87320eeab15c04b07261e6ab14c39723de0f64b13c6150af958961699376a9ef052ca7b5623821205fab10c2d3243d587e04380890bb93e7e06a80cf1f3d5676110959cac3b113c9874725806a1c92b0dc1af270d586633e86cc88b7116c23085dc8f3b0f941c983c7074e1e543ce56178c321bba40bc33306d2205ab0ac3770411584e33386bc8db30dac11c86d8a983118c23285dc84f709bc13d85dc84bb01cc03a94c084a7094c2da825c8aaf10142ab561180920fac2b387050eaa0812b07c02d03ed514e01b8149008e0fdca29560d804e030ab05c215039a07a2b04c23304561572b03d4630229581603680710a1d00163cf92bd000a0f1ab01c08d04de030ab00c1c52476045216dc2db0605484607492109e5f0204056481990323cbc0c38f36abff134c74d55fd86e205e2afdc08b24e557e6026805d051a0a5aafbc36b153d57d60668e749bdb16346f64c598ace3162af9c1431da303bc0954ec58fda1f7a6b3c5431d8a359c1d28d951b1f161c6c74ec58b2a16246c683a51be93ade75b8ed11d891c9695e8725022957c606b8083017d5386a7086f69da73b4c1c28ed4a9cf15042a18e1b29ce3842af7c15701f2048aaf6c5871a0557ae1bb86ee8eef4af43bb82f8a91b0bf4a4683009d6f087410c8eb68e9307343a44e5d81a2035472e55e9940e162450255e7803e017405255e5ab7a3abaa7ec2d729f9578e1178300abc3020c0614ec79dc6086476355df8e5a04b2aedc0752bb557762a085431c1a385c2ca8e14aa471784a9155bd8a82150cade4e89828a052c74a95a91d11576e03b8302abb305640d381ca9bef057c0934d678a82150c6fd8d659be2161c6fb4d639ace35942c48d62abaf052426895d5825a574e3e784fcab9303ec09255bdab7a5724520c58d0b2a2902ae8c7d30a0556a60ab95a88e1f1c3c0e254fd8a82151ca7e4ea38046029274ecea31d3a0aec73e55cf828a04b2ae6c6510cba13b2ae5cf110d423bbaae4c5410a86292652485891485571e05a846cab8b15042a185a2ab87170428c534f8bd60e949a755c188020eeaad8c03d2b6156fe77e8ec30a963c62adec5410a8656ee5228a4f0b0e292aadcc161024d56de426877d061d56d6730818f1d1556ce7598e61031e061474595931d5553f611581f69e27052c10c94fc9d333c1478984d31d3156c607d808524e556be33d86d0ab5b1804344925c8e131c2427e55ab8b8a172c14442af83ba0abaa62c15d298956a607c8120ab4b057427095a4ab4f0e5c1de55a587fa143aad1c13b09cb13942738662ab430894106559f81f2055c09d559d83aa07caacdc67d2661160611182310b0156661558249064d565e2c193990af556562b1822d0ab5564e0b19220aa6f19a4a9b559181b24e1aac7c04f009a06f2a00d401109d15361d2854c9063124c2908830aa5b54b4415558d845607eaac5c5430d3250faa17c35b285d50fe24d943eab134eb436b51eb8d2247aa413c53d104d561e35d92432605561630c84f0ab071fb4aad5581a76649a4aad557fa60a119aabec6bb2af74e14351557987ae50ecab984f30b0648e4113802904114e3e301853d0b1a4e3aabbc7bd107555d642187ed0c4955ce1eb869909d141663489058aae3165435152278a86489aab7d2d910aa49728fcc68123f155b63ff88010df2213c35e837f24b954d6a9a854eaad7161c2ff955aaad354d435155678d464e342b455658c32119a3b6c76d1059558e92e85bb061912a63b787eb10460b0425486a6aac31a94aafc7eb1029557634c857aaab7179c3135559838e) (ReplayFast.packedGroup 6 0x3baaa4ed73b048e491c1b386b7094a14c4b5c971d08e6122c240949d065e05d40bb812501465cb4b4797432e7a0a64114806904460784999927d0cc6177422286870bfa0e8c6839747102a18ac31485950bce2e82ba3c7e50fd654dc3528e3f8b1a38faba1d2470c2e17742178eeaae770a44b9e572da48e5cb4671549da48e129414d82ad1dce0494671949d24615ce603b820c8127024c0428442ae3b491c25291050b4a049c77596ad07815276ad38eeba2c23fe425591509dcf1294a42868d09ee1a9c7758ee72939391e6448ba71c8e295412d8d9a84eb5c7413a95aeae47124c28c56b9809e01340dd527787fe5cba923c2f1187515d632a959684eb5ce4378835b2e8e091c1b384a50bea19ec35b82fd2e865c140ba8177024a15d413a973d19125d0452a42758bea19ec99d82752e465674b5c81ed051a02cc14c42758bea19ec92382752d5a00b40f0972f077207b4b9d527581d20a622bac5410c2e177493a97490532019402e80b3051a15d41039276ae931684114855ca4eb150430b85dd050e0a14ace8575040e158c331804124e95d0e17e84a50bea19ec2a082ab2e165c94b9a8617248e5d0aba3c29106b61bc4ba2c2fd2e87342cb9ed73d187550dea1b8c84ae83044c7f8573f9c72375428e8e22ae7b0bc4882573b853203a4a744575ab3a15d42ae57398de22ad2923c67b0bea5c9492096b9248d5cde15596d9065d5cd602082470d6e17741cc83b925225cce02892eaae6316ac2ae572fab2a16ac2ad5725ae1601dc20281f30ab95c76b8e971f95660d9c37994f51a0a342467f866b2e3e1a2c661972f2e4a2d32b97c3671a1253d467f938f246a174c377869719c15cb627b9160ae3b5c74559572b8bce0962b94c4470886010493e57258bfe1634b879724ae4f1abc2498820ae4b1a9461cc2f1187147b62ae91ed0ac55c8e2ae8563080a4902b8ec6f32e3a0d92b90c6870d2e557ab8ec36729ea5c7467f853d1a0a17fcb8f8cc3179234245a68ced046e16342f386af08265bf2b8fc3672c925614343955f8bfe34245a68ce10cd616342f384f70c4e557c351571d854a1a0ca7a85412b4650a434b9711ae22330ab8dc30105cd5c66039822502460b9ab8bc1f1242e0a14b8ac28d2e27036c14c57119a0a342467f8ce1271f19ac9c7570faabe556ab86c0bd037147ee0f791faab475c140ba82470d6e496405e96c90b4a088c14c80e901ca06ecad18468ae17158caca81f2ae1344dc7f884ab22495c1e34486911bb94ab630e92acae0b091c1b8832e8b8710442e187f525b21f7c1a95703a0b2125428f939510995c06b6c9204adff021405356fdaab64a2c40856fb8b2a178438a875d0fda54dc12c84270c5948161529204a95719fcacc82a506524816b7d80fb240a52ac17256fb854a54f40fa80730456048c17255438c8a550ab7ccc8f06d63352aa5c6172a9615f2b7bc24724695bd605a8468ade71654b6b56f1a62a20ec90691dd0cde17a49d383110c7616ec92e56ef8bd219bc2a756ed8bda0964b75c18507155ba634486670f161e2437c91dd29421af2b6bc6052dad5b9e01f8069007a019c18082e0a7d710449f593c6adcb5234171448989161222b71c595294a56b2aedd5db046616b2b70c6010bc256b42ca952eadbf34cc510816f1bc91c0619985e12dbe1c0419d56df83ca08e412a56c3907616ecb6156dd87fe0f62b6dc60b0b0e5b5ab6cc025005205e2aaac2372aaa0962ab0d5610c4d5536a3b95acaa571d8442353ada75a4972a19d52b25aa50ca19dc29d067655326f6c5951bd955be19b956e800b0fa400253f189364fc2b00c14b2c0158ae1f2962aac0f051cb03561184325842afcc0612bf157deafb8ab4a953054ca5453358d6e4cd280bc053202d1ebe2f287ae9097104442543a787e60e9ab49c5e32d255b5e2f186268db30cd436c52f981ea4be2ac4c6892b11540e07a95028267019c099540b81f2502aa72c23329c952ce2db94b2a4cb181493256c78c265b1aaefc1492bbd5876067961cac530fe4b1440578292015a16dc16105b53a260a98e88a9f3052ca7c471781961c5aa87c1492a1d535607194d4a7031a2c9c056d581c25aea27fc15d09fd53fe20494feada71024920567f86b659fa2abc22d0aad5b4634b9428aa6f1784a9b48278c12209ab67c22903e9525e067949696cf178c5b34b9f8bc62e7a40fc68f103d203e0a1880e901b1a3c406401181ae0042b66c15f2985580e06d9602ab4f0fe4ad355e181ae5782a7ac69529e95b2e2fc91daa7530fe49d4532d87f64cb291fc1d5247d48f61fc923ca17300fc85c56c98c3a02f414656c78d2a565a40bc333102d5a76154969c902f0da49888816ad8b4b6442386bead87483418656c18a42145ab5fc5b30a2d55be1b5816f2ade0c422dac5af0b6a52c23f0c22f0fc15af630b857ead7708a414c56b9845207ca27fc4e3027513ee27d805909fd5ade07180a8ad6b1a042b056b3880e143ab58c5f90da112de25b84bf0cc5577e26980f50259004604194b90c3a02fa002c04b09a6004400280032bbd5abe02381490e0d50660f9941903e95ab603b8071053102c622880b0ad57172423643a788a211ea004c0390f2e1c1c00483a6ad530384b1a56a78ba6176c23856a5a73e168a0efc1df04995a8e06e80c2a42308c490856a18126)))) (q (q (ReplayFast.packedGroup 6 0x20cc1868387071618ec14f82f505ee1bd4932955b0d46081440884f90e9e1d8c37b80cd04d11bd62c285950afa15ecbc28cf6872b18143b287ed0fe65014aad41ff8d1616342ff853d0d6219ac11f970f05ea0bdc5a688ed11d20cd42f396fd24ca556c0ff88151026204440e88010fd61df43ac87630dfe15a435193d1061a0964134838b072a13e404080f701a21bd2b87c68b0b1a17fc352970f16995e16a6486832d1d5e0e3498822af031d943f682650c4e50160fe9404a62308fc988830caeff0da45e4577d8c261a542be577b89ee12babbcc6192e9912a633584a8aeef100c1dc55058e0e5412bbac49308261462bb9c6952c2d5d3620b974c8997104c265577188da10343fa4425884a18a2bb7c337066a26aa0c0c02703015db6240976b882e110a0c0c02b030129c6563833514e15da61d2971caecf18fc3fa5765881a1462bb1d48724395d86308929708a209a2bafd51903715d7604f85f304b15d6e07080a4ae8b3ffc7bc818f214d2e86117828e84eb09d4ba28ba0aeb30654853439987321082babc6f115655d56209851aa567180c95957478b1a189a61ccc391a115d1637897452e8d5d36240846cae8f5d1c952974caea70d3453851fb8d0647eaba8c6550ddd5c5ea7a82a50522169430d942929861914b8b4e419ca239042c48e4aae9f16547265747ae9e186cba3832106361bc41b282a5094a53d4a148645223a1694a619717abc60b9cb8b957eae9f5d1c18d974d85224472ba3c6f106ca0a94a2582912e8d5d2e7f8906503123da2ba3c6f12e8d10ce219843b0bb95d1e88e974586ea2acaba1c2d32209512e1b9944aae7b124cb9a573ba0de42840c28f74ae6f513428355398bc254e2b9ac4110a315c762f085952a6e1fbc3134ba197421bcab80c4172559453e07080a89c8f17142e8843c9c7f5c041964ba184ea391cb8e8ba11c7e0a448a7867f2e3e1294b80514f969e16948a7571d9c8e09d45d08e3f05222d3c12385a5065a0a948a7d2c7050e453c8a355db8bf24b025d0d7351c7e12945d0867f240a5ac401683bf169e44541a68a47141e0e948924ba1894a57245d09115229f453cb8e4ba197422e8c59b8ba7135a165408982f1229e4004aed8ff6ae6b38fcba282a50cfe59f6b3e832ca29f0d341a48b369c7f0cc41ad9745229e0c6c2d292c71c7d453e14383870f1e1c545a7914f2e6a29428a7c291050e12942d28127258e453c3e08eeca29f0dc48a757358bce291c52a89cf0b2a50d2b96c6050c4d391e72395af0de547ee2fb855b23f61572b90d70b2e4a0ee293cc02724f15c7e1b896f6ae3b0d1c4e757118bee146420685dc9c8f391c1ad86f29dcf016c3df847a9c8f09d47738e46ad1f15742b083f9072e17dc1dc563d80e201d40e554ab8d1a13dc3535163a12e3fc40c190649c8f391c18d82fd050e1294ba285a50f82049c4c88eeda0de42840c18ff89dcf09d458683711c8f0bf471fc287229d16067fc906f03123dd220cc29122090a1e9238d0a84eb106413a86f12e3d09d620c82751a1a0d9c25294ab05fa0a1c5898b17248e160425283672956458c1438b1726ea091c19582ad05fa185c923836702f2022c14487c1228e0e04850428786ce458c9ba864d2d62091c19582ad094a52acacc81771c8e38fc14d82fd094a520c1b3924711e23bb467182870b03168c2c091669c7f32145d18a511c86096c6cb45818b2a38fa143c6170cc2195417e84a529060a1ca42857b1dce1604a1c548580a60f5401742878c2e0a2414381ab005e0f542794eed894a521434684f71dd9568e03b850ea2c712941b394ab161b342c17e973a883309d420c8b0d22c548e62f382370b1a5bf2588c0e32c692c361b283672472568c588836729ea50a4b908b0cab470a94a7a94290c8a194434b95a32e2155fe85c8285051a52761149712a4730d9c682829129ea168c684836729ea33fc2c6913ca2c7106437951578f7a20427cfc285050618749ac4ef18b1a55fa3e0c5a50a0f03940e5441986b60bf437884a529061b1c13a83671a165cec8ab82470a4e14aca368f9f065e10643e085071de2024c0bc802b077a5272778d24722c63fe485080851eea063c4c847c186ce0bf4685973b048e5cdc0fc84a5290651b427a92471de23fe486b82b71539106617e8d0b2e76091c1b384a529063e7c197946d02ee1f042839163293a5cec1238367065e05dc25283bd0832110c99d973ca2c7491c25280a707823fe48ae90a122a23dd4213818f141d1f060bb84a528da13d41238d0b248e0bf4a418ce30d1a1a9c41687c122c648e4a4ec447087a546499d85d1051148e620183bd0a1e106403696350885458e2528ce3290a491c0538ff922ca457485084ad1eea052cb1e4f9f894a51b427a973b06ce0a6c32a8661063e0ab4a4e92391de2133428384f300a6569c7cf8447087a00ec9484f9fa48e458c7fc915d214241bc81f95191f3e060c97c4ef1a48e129457d94850d1a3bb6353882b1de23bb43b3549d855a0c7c32f84a528da06e40db951902ba04ec2839163088e53a4b9a5163a48e12941e08ff922ba42847ba9151263e109c50751578de22ad413a86f106b60bf4b9d8247248e1294a4186c70d8a0d9ca4e8df72d1e569c773832f033e13ac67184f7207b458c81e84d522ad3b9e923829b24623b9c671568fa48e) (ReplayFast.packedGroup 6 0xd444cb40f7a9ea339a079d2fd0389004e0cc8c270846004c07982f705ea0bc433884930bc61aec42087c30546211c37f883b0fb21fac42187ed10061d7435588bf16720d3c0e985192f3a325ca7a83670716099cb9585bb0b7e5a4caad80d50b3a1a7407b86f684cf01fc06881850e1d074e1a785c10b72104cb9596932ab60746069859d1dcd03ce00981990ce2178c35d88470dfe21043f59797192e53d4bcf8b388027309c21181990ce2178c35d883b10821fac42187ed1006124c0e8801301e65e740b592af1786184c34a97a281e719c42f186bb10761f6442087c310861fb43ae84930a3217042dc841508265e64079834f2e565a4caad80d30b2a1674350847b04ce12b2079cb1b168e1a54a14401385ee0bd417886710926178c35d88410f860a8c211883b0fb2210c3f687650d565bccb6b86050b0a16742c686a10d3a18a425684af074603cc28c80f1002630cca0d8cf081e7181424985c10b7a105420980f283a3066433885e30d76211c37f883b0fb221043f5849329565e5c0e881d302d64abc5e195391635074e28c84132d06074cbcd836729ea1bbc34b8cda83a72d04b688b1a83a3097c14881990846178c33886bb10861fb430286292dae1614b7988410fd65e5c42386ff10761f643b2875d09261aac0e9853f0892104c9818451089a07445a38cf1069e08dc12a91f30bee078c76b923d0abd14fe2ce81990ce2178c35d88410fd652ac3b5913a83a70354067838f03a20d3c5a340f78ece4a2c07b81d30e19004e34a85850c2615f40fe860529ea07441b38045019e535c382853f00261c2c3b343a9a4760712151c035007212c2133c7bb0f2e0ea20e8c6130d2a53d42be8367288903ce17886710bc61aec42087c310861fb43b2883b0d565bccb6b859d0d421a7431484ad095e1d9c1d480f30f2a1e6415187b903a211ec0678266af4713c453b579d8d5614f42ff858d0d1615acbcb96d70ece074417882f501ee08043a982a2af331634a5657978b1a1a2c3525539af2e5e6a76fc5f70abd1dae23d85250ed61eda613c199184e3b7c645816b255e0a4425286710bc61aec42386ff10821f0c42187ed09262cec4e98bb7069e5e9cbd14edf984e3b7c33885e30d7620ec42186ab2f325e7276fc16b255e0a4420884a50ce2178c35d88470dfe21043e188430fda20ec24986ab1dbe5e94bd38b1b013e54e2bd3c671094a5b5c3509539031212babd2c5e30d563b7c1a897a29dbf265c4d782370c0a3b7c94557a3aa7206141c74c27894a19c42f186bb10761f6442184932e7a14642e0840d0b72104c61387ed0eba178c59d8ca1069e0954b49955b0c32078c23985850b2a119c654964d0d061582bd0c58d2dad5e7e1b3979a984f211c37f88410fd6309c59d8ca105e252acbcd8ca506ce5922bccc6710bc61aec42187ed16725e64a7a8c970bfe1634aad579d99162ce45da8411046e5a0464b86130d2a5e5c1ca579b869e0e1abccc377153d5e5e1b394f4af2b0fd49ff57938c06189abc1c53d2f055e461c18196a54704340c792a305cd07fe91b8124833307fc0cc8d0a8c430e9433a853b0822179438a87ab0fea49143108428af1f05bcbc5578d8706425abc5c369047e0c420ccc1ff0332341ab7ec2f12df95e2629e928aaaa7554c2165539aa723da2aa8c09f1ef11e1619b8369047e05bcaa8878506215e1e304928aaf0b00b41d6970aa3cf19ac8f357658a325d5e2e08310a95719aca55540f8922503ab87c6030ebd5bf614e9456aabf0e94a9b555182de5cf2a9cc0a928ce029c0368023010a048c8b147618b2a1d82a98c023024550160d181caa4cb187423351e78d1a479a927d5310c51491e31d82c0a1ab035497c47fb821205fa3b0c5e70a9e1fec3f28761102a095461dc5bb0c4d2cd63ae82588ee3179c0f285952a72153c31d877091db44548a78f788ebf11d431247358c0616542f083a508ea54dc13ac7ef0c4906660ff86f304ea327c476835d0de623b436386c5169e23cc33589e7166a32cc61d90d505ea0bdc67782390bce0cd4249816f248e0e0c0cc80970136499412a81e30e6a0c4c3c087830fda1bf49274735894a0a6c15082e7021a57bc3af81972032416c39a812b0a5a1f0c396907d2cce12c2932c7570ec21f6440e924f8a3210342dc924f08851d7ea6196cd0b4a425a0ccc25903321ce43af524782de124c11c833527a21e043bf8783241a1d743e186fd0f125cac28c838b012e10340c78445074612c286ac6f311da1b1c5a789e7166a32cc61d8335220a16946779105094a124c0b7906f2d52530c7ba8ff9031e0e3c850878b0a5a49fcbb284429877279c5a782ed28f60b4ca788c3b06ce0da455a8bcb19de05bc8328ff12c6a3da40c7909727d206841128282987708e419a83870f1e1e2c3ae877d2e560c440c48ff0966b08e419a975d0eae1f64906835319dd23b65a7833511da5ac4ad7867f19f2491c17e8c3b03ca16548a4955121a923b611c8cb313ce33bcbae849302de10443ab87d90a3123a605e974c8fe705bc58146f5831212c20ffc2750de25d5c0ff8d0506be0bf461c8c9d0dea0a445e490fd102e2cd23b1c37729e907fe6848d05193a07fc37ac61b06ee53d437786870d2e557c67f41ff8cd61294bbf8bc9047e18140ff8cff0c261a545a688ed11d20cd41ca87810f1e)) (q (ReplayFast.packedGroup 6 0x12443a95651810a5942a58c36f0c1e08fca5852df8b2a1784344866b10a2213c15087150fd60ace2a782b30d4912be25792df0a250a862ca853b0d121ab43358851109e1c543f582a110451bee055828c8d3f1844207928a894f104c25345bd8926044c335829d02de0cf434f85190b8216f437d8312af8b02f40dd54a1a9421aeaab1d1dd241a558a9d7d43b275e55cabe1c6070ad94f5693f86f927aa5c8aa01d1f310854d0e42294028ed34d0c35f469f853a19ac3ee87e30dfa1f0c3b792d9095e0b04189869f0b7e1da2b98c3450d7d4ec634684f709221f2c3f584d72762479ab92c1f32e4a5cc25cfcb9f0d755f0604f8f6eaf7f1a5c33157bdadfe3e42bddc6d90ead5e6e17886892f355ee61658662af6f47743ab559787ae1a6430a9596af6b0db4bd257b3813e3e44bd8d14f227d5d46ba8832ea4f749ec8f152e38a3e4b8abd7c0bd05055eb680991cb095646a2bd5d20b2f53148494b5417904649fca0b46438d5a190abd3c51f277d5e96307925caf4720ec8ee95acaf3f18042f193acaa6754cc41d579d86a21afabcdc347105112a61b586890d5a0bc414e8333296612a43bfc77f2f35190ea59864310464b64bcdc84f2ac552ce2df94b2af2b0d34414481f8b124e049c6881eaf1b06ec0db808b018551a6307836d06a251a492e57898be20d3c9d6578786c64602bc1c4ed09d612841ed577babc206d2147c223051d5d9e29e84132f0d4ac635a861b2561537603894dcaec312ac8a95747a2d256e48095717a182404c0c78f90ae234ae4b80c291227d491e1ba86ea8ee7124427b8772906b1a5c27847c988020f023b9c66b05e2044c1a484af0f921f1c3b98835248d5a0eb418b40871b1bfc1c656fd86ee585a3fdd6a10ff53d1e0ca8f46a48f491c35356ebacde26ba71fc35b2b5e19fc1ad967f054a1b441ba85cb1c7d5a0e52e966f1635548617895208af7184c2bd566f8d2e5112af5c67b2aaf17d42b1481785e2205aaa5c6050c5154e6020803f0ac554861a38770a9af1a5c27454458c3657aaa18c4912ef52cd62f893b3046e2cd4421542d8a7a182420987f4a7bf49141d29556a68b14f4a16475389ee479c3a984aca5fb014c99984e502154a8e11b975c8deb20ec3ec973d092621043e188430f561bd4216523ba41a23a276bc3f72cdd30ce2408530984f5d9c18948e98b7e18fc18647bb88e614c23dcc2072a951e66197832b054a0d923cbc2f522091e560c48f568ea716141d1855a86131204b80426b848e0dc41954199854a5c12009c1990d72004c37940f78092011413540138332004c07b87531a060da419c86710d561afc420883b0fb233a4249836729ea2abc5e28cfb0c3614f4345882306125cf4bba8cad11d232fa3a9c75319d11dae20787f48ea719c419c86bf10760a7c4f044a78c221fd207bc19900260ce407b84a706d219c42f186bd107621041b394f50fb219c43558ab1178e33f430d86ef0d2e337c2489783061233acbba973d198223a4657470f889a15a2385d49302a25e52253c6710672178c35e883b13c60a7c67540f78332004c25380f68ad705bcbba44a78ce2178c19c86bd10861fb434e836906ce19c419c85e30d7a21043f5876f0f860c1435c94f51786277c30d96fd0dde30cc32286550d2e336c24884f7295612bc176810d06c60b92150c6a3094e54da07bc19901ee004a0b9c23927a25bacb9540f78ce20ce42f186bd10821fac41d80f729ea0a840b9829f177e186c37786970ad50a86338870b13bd03de33883390bc61af441d80f706ee25ec14f8aa881ef19c419c85e30d7a20ec07b8173177e0a7e90687d9092605bcbb241738ce20ce42f186bd108e1bfc41d920d10821f0c42187ed268a08fcb6b830d07160e1c3508641030612ba07bc9af0ce20ce42f186bd1076483442187ed0eca03dc19c823f0c0a5e2ca3c96d704ca0c34040859f0b1a0a7c1508173040a1d4c399470d80a2014c2c1470b8bfe5e6234ec5ff2e8d15ae6738cd70b1a479a133c2f704cd03de33883390bc61af442087c309260a8c41d87d9241a211c37f88430fda1d9407b8603047e5d8431440f786721814bc594792dae0e2c1c38045019a524c2ce859f05ee4ffa009c0131a06004c64c801303321ae407b83650d3a0bf42b5914681ef1c2c41d87d901ee12941528aaf0e1a091cb82816b2e2e496465f977519d11c3667480f7178a124ca7a82a50e16211c37f88410f86210c3ae883b0d3a19c435589e119f62d2429e860b0be208dc945825504b2104c0f18cbf0c32585c9ef864509ee4a8c257470ba8621a761a78351134d15ae1788c3481ef0dd455740138332004c07b8c9a8a7f1a0c9e440f78bc615aca90884310761fb43ec80f719d6124ca7a8bc7255e05ac29f973d195d0bd6bc6911c81ef33ac2f195211076210c3f6875d29ea18142f186ab05ea03da2b5c375156114fe35a8b4b19fa2f1cab5861b048e50a49578cf50ca205acb8842f58bc61814314847329ea1aac5a58cfd069e55ac11b853d19ea4a2cb9585f7081a104c04b8cc108821864b2491ef08cd03de5a58caf19fa08dc2089788802706640098c930bc619c407b884305e907560ea820a882b17fc2c6868b0ad503de3f684150a7e03dc1b98bbe8a7f03dc1b386e30dca2d0c1ca8ce6882b17fc2c6955b16850bd6b0993b303a7) (q (ReplayFast.packedGroup 6 0x4c2435e4b939a161a145c98beb802633425cfc6ab0a76129c42193c697270b5433f8645248e4eec37385fd1a062e4c684470f8e1e18925c9ccfd0bc24b2c40986f9262a0ce464d42d58d060b5467a4afd86725e2c96a96129063490cbce42d58d0a1a0c6658b9f1076477442087eb15fa2e4c3448dfb05aa1a0c9d893bf1062147c5f593af2f6a2ff29d7c6650c964eba9d8cb9f1076477457e8b930d121a0c9d84bebaf6a2faa9d8d7b518112e7e3418dfb0cca2e7a57ecb930d1237ec34193b115fa32ea9d8cdfb17260b54341957919b24ec4420943519520c2455553b18c8a185c9d8851f19c955e65c986891bf60b5434186650c965074ab9943b195213d42c2957b28692e4e16a8b9327ab004c9dd4ef187fe08b42d64d238c2a55e25c9c68319f129aeb9e9243286916c63059798860f1a2c2d89295060e2132374c5d30ddd0b5616a86831bf633c430586652f3233ca16ac683178229ac16a868319f20b54322861b00261ba2535c68305aa33e41bb868315550b56be182d506ce37ec34186651a4627745358c972e620d1441d91dd053e2e4a691c3671bf61a0c1b889dd0cca2c14535d86b25290b56be18dfb0d06199432682d514d6348c6a2937506621afc41d91dd1725348e6fd868314d62e4c42686f92e6228d25c9d2951c4929ae3448dfb0d0619942d88a6b060e213494a8cf094d737ec341866517262c1494c85f114d52e4e3448dfb277e148434186650c9a2e4c94a9299109a17bc9ea816b2e0a344c1848d2297271a0c67842d58d0633c43448dfb0d060b5457ec83119c90b5616a868319750b56be18ef10d060b541848afc85ab5f0c3418ef105aa0dac6a242d59bf61a0c332864d048e4dd4197833105aa5bfc0b586bf108a1ce45c98d79146a476404f83831ee93bc630386891bf61a0c332864d30e6091c9ba832f066205ac35f93d510761ffc3ec973d2e4610347788ca8b0e71a0c1b58c949de3187418484811de22c1abe1c683178155f634585e30b1a55f2b39c3c303fa5f0aa52c60d0a421b5a6fdc67f0d0633da6fad673105537be34494a5256d37b66f78dfb0b1237d26b2cded1ac961c66d08da30b2a3672c37c8430fda5b5ac36c6d3002539162c685871c894b7e96f92b6b0d74954bce586988ce619e1fe83dcb0cb039414c5863a4d2552ac30c681076e111caca8488b0bf05ec844564588125912c2ec4112e05616e178866d0d4961663009702909717cc04f884aab0f125428e9586a61b147498658578df24f1ac2ac4130c1a5c0ac29c6890dad61461a8946ab09f1be4360584d8de24cc23a8d1e70e9351dc82c472b842a1d22007c72b0ea2003ac25c4030082013406d87e0b093057c9105847814e02a4b7f914f28ce008c036812122c5611626f8468b08749141d29552a8af0d24a2b5841814e5bfc125832cb07f008c0368120a79b091c9e6583d892a147498156efadde4c249e35541a3f20edcaa0583ba50e000c38456bda7525af2c1cc4c3093a0eeac1bc0ef0e4952a620887f4871352a41c441e9842a07a2bb3c6af2ecd5cc63389730b06b0d349515759831e5d62bc2c5f72f095dbe19c976eb0670db4b7043a7819e0e9a058c0cf016104ce02f81328a7f150429f54278cea509abe1c68f2f8560c634b86eaa86b19c49a552458cea49122f6c5ed286960be90d8079009a11a29c4c669271160b603785aca6335e3406d81ba93274c6485e4823847e264a2bdc6950af516fe3ee87e310464b642df8312b057100c287582988e6110ac0ec0753039609e0ed8210b04b19fc998582384e20a3ac10c5f52a71607e05e920eb03b01b4246581b874616149b05819847e0c32959c5e52565605e19b833914ad5f9e34c97e6b02b0cdc19989ccabab0e5c1dd4b6b8bca2daaa50c82d10561be48ee94a0a50f0524aea447988f211521dac681099213141da9286b0071a1426084c50762600ac09c1911fa5604626284c90a160eea3b5c5ef0ed5603e2e88444b01b1ac4307823f0fe9602e33f86ccb01313d4299474d8fae1d32c03c6b10472179c3fa5805aa6e55c41d184f5098155c633495708eff1fac3bf5803823e01e2c00c3a309915ffe282852eaffb0f0c40657fba5b221543c186fd092a147c36f97f98b72146abfbc4ed2feb1a6491e57f38936141427584ed0c8a1a6491e84c6afe3141429953d9a7b2045a101c58d104d07a60e6820303d15fb624d97ecafdf126c28297deafdb1414ab9543d882217cca1e57eb82de5cd2bf4c30506b95f9e1eb84f2afcb183462d57e38d32185c2be49b9868226e2b59c5332d6614d23ddc6a30c4a13d43dd43ad8bee49f41d6802eafc357bc27657df8d3213b21d6c3ad08791d4e3358752860f1be49ea83070d7d55762da93ac8b63124c2d84257846e095aa99c6172ab9208692a93c68b6f1b0c18645b1904216c42db95330d7550c63359430afbb178c35d57db8bae174c35b88350d2e0424a5e57d9845e48b2a9ec2a505d203eca9e57d787a60e82150c2a12b595f560ad813aafa708fc34f55c3a42e0a1218ad5c3062955a62ca95692a6d5f461ad92350b9650ba9b7c66b26dd208635588211046213442094a0af9f16342b452b78d124adabe6c80b2f97482c82c54258cfe0d6ca1257c98c024162be3d6a102fd505e35786d7109e505c4264c27868208e42f38c268ea7) (ReplayFast.packedGroup 6 0x210c41d87d923ba483418a88410fd61a243328be305aa14ec2f482df09264f1c421883b0fb2477490683150db6148419c836b053e26c25f1d3af17860ce41b587f6862b183c18a4a31849e1fc416a8a31163e3372518c7f10daa1b6c28f836b067228c25edd54d2ae128c612787f105aa17a43448665275a180467447f18db619fc518851f0fe23382535c5892acd1fc612786db1462148436a82d50cfe330c3f88cb106122f241b796e11a091fc636d85210cfe330c16f849305aa37a43f88cfe8dab1b545358a318cfe33b236aca6b0daa1b6c33f85210a3e2f6c5188e1b1ca246b45f14e518db6147c29086830cfe192c7288309198539461b882471abe35d46c892592d9250ecab982232871386e53586db0a4219fc6618e1b05be28c4535849305aa19fc6f48cfe9c3729ac36d851f1a3319fc6704a318daa29ac12782df0db6147c16a867f0b12346460292e5061235d45c78a310bd6027cc214d198db6148416f84930cfe330c3f8867f19620c245e447f185aa093c2c482df0cca192c32287f097b7093c16f86db0a3e148424982d50cfe1994325864517b634a46a083091a3237a464b85890fe34dbc9a787f109ea1ef4bfe84e89bd31994325943b2ae6161427a934e9b2b2fec2918be894d7093c36a82df0db60b543268b1f1b2a14846f48e1b2e0a05ac5358cad061232fa724ccb70612329270dc24f05aa2c7c5e24de9849e0b5458f8c989b2b0b541278ce9163f17a42ca93c7136718049354821aabe207e98494348dab093c34482d50daa4b2a3ddc8330f751d7e2ca875e85bf093c34482d50d0a4b1416f881f06a21b544d9481f85be0b54962824f0d121a1498a883b23ba5ed45dd46d590425ed216fcd95258a093c36d82d50d0a19946f482df0daa0d9c2f48689103e11cc66785950c4a205440987eb0df21a941bf9314903f187405e85e90d124ab423483c3161e07f458f8ccd0b122034ab6881e963f0f5c663851f19910b7e6f482d5258a17a412786db0d121a1433282df06724c543fb88410fd63324666851f275e331a16fcde905aa4b142f4824f0db61a24342866505be34bc28f8d2d29424a649d78c9685bf37a49628b1f049e1a14326971f2e0a0dc492c833105be05dcbad96e907163dec801818f13ad37a636d86851ca12fe619b978a963f093c36d82d50cfe1a1458f8de90a42369457683091c362fe258fcd950cca1a1412782d5218639248e2836d17ee1654ac08b1ea38b0b54127868910424972861c6850db60c24728ccc90a4232d236dc24f252e0b5436d8821256d1b6e36d8685199d1b6e1278689252e430c36b860f0c1a4efc36d8e5119720c245df50c385aa208494b50b7a16e149c29490c2a16f471429590b6a52f4b1412786db1ca20b5433f864b25962f249688cff252e37ec68252978d1213dc1848ce119da330ca52884d24fe4a5a968d2c5049e1a2416a867f0cca192c322858925a2214442788030fd6203435191e7078613d42748ce0a597093c33f82d53066341294bc4f52ae6330c94b8ceca58b19fc3428cd2a4c31f649da51e3a416529236dc6db0cfe1a14669824f0db61a2416a867f196233b48f192e324f61f7467086070c1a1fac67f93af19851b6e1278e510d120b54342864d0db64b149658ca327d649840b597b52e0a2eea965d2c50d0a3322962c24f0d124efc653824f0d124efc16a85e9286a210c41d87ab23ba1b5c2dc8b43258a276a36dc2d5049e1b6c2f486890d0a199496593bf19251b6e34483390db54b2e34486d32df2507a728ce51199546b65f98c05283a3072728c24f1b2a1a249df8aa88db74c5441d91dd06d61b6a724c6010c1e2fda70dd8331bf937ee34492b728ee55c26cac6851549332e33f8ab2983f08dc17f4b938dba1b6c2dd9498961f176c231828c961708fc25344b189260e942584a6f8c9619142794a4f874a554ca1347378f561cda127c24f19d51bd62c38b0a8c770dacb7843958b46475a127cb930cfe1a143228ccb049e380472886010c763884348851f20b249ec4288d990fda1bd47268615149e30841b683951749293e33f830916291bd616a867f2ad62e9231dc2d50cfe093c72885e117261a1470086d30de6332c31d86f51b325074726868f162a0c24610972d24ce5ed237ac49305aa1a0c34286650c9619141d2934f09ea55cc27485a32b4e46b231dc5850b0e50ec726424f97260b5415886650bd218ec9e3973114de1bd41278cae8deb36541d286f5149d29be6fd8ccb283a2e4c16a93c7107647745378b0f1c920c2434797b5183d29be16a93c7283a210c3f68e1b06da2f1c1848b0b2ad629ba70dc2d5283a17a4332929919f937ee5c9863b2e620b549e388430fda17a466582b10cca191470d8dfb0c022be41848c0306da4b2c70b8615072a2e32b98c6912f4d37ee70d824f1ae518ee3428cd0862b0dbcc06925d0dba18ec288831499972e4c16a8ccb0cfe3422665c5e9250633025c9cccb1bf62e4c571868515d619149d8c01323fd37ee5c98b0117261a145758dfb19964ec4542957b8c361914abcc0130dcd4ec616a85e9173e08dc53752d58b0e209a6fdcb930cfe2c523a6c16b0a351886c31934a849f21043e188430f561c5424985e90d560e943109427248a10b425884ad039e16642cb824f029e079c3a6850099972e4c58b4bfda48a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fce3f989909d1f3a3c74d85671d213b2e7658efeaeaf112491e548fa91e0fdc1fa8f08a91f523c78a575587d60fa478a4ecb9e1e159c76555a18a86151cad0571bad865c12b8cc22f24e95be616982fcade30b4cadc56c382ea05dc93956c188165aae11885a8ad2f10dc1dd4b35869e2cd2b3cc5430a8a13841ee56738976571ab1cc1590395169e03885a6ac4f17fcac055fb84460a62ae3c4032cf53b4e6f08da70a3a37aa758ced31d6155f62a085472d9d55ee06c81caaadb3b0c2a58efca9f3175432e85410b8e151432484010806110c26283be8017002ca7c5567820257ea2d3c06f0b4d50dea1b8dfeaabb126c282929e974303945d052e9880e4ba2aa9c5e3250551a63339468aa9b17c4b09552f86ca0ca2a57c5c52d5552862029626a937126c94f53b9892a4ee2a4cc5ef0cce1634aba934aa76b191432593b4a3675eaca524fc9a37e3f2422791b2a8af1204234541f8cce55f29fac60d30a54fae30986950e194f7e1fe840708cd26ce33385e30c021a244d993df06fe55829efc5e30c0254bcad649b38bc626ccb0953cf86ae46b260fc5f1183d4f1e01f963884d308dc13453bf869e17c41b6946b2f494ed6027805309e54ebea0584eca75b12042235393877e569c240976d2a3211a222cc3fb2466123422c85dca6df105c1d597d6a69f1934193534586824f3a37dc1fd0df54cfe8b98fff095645ea19dc36b06754c2634897faa5c70d6cb7b52d18cf2515a1acc5f106b21af2965c413307a4cfc22b52c5831e3dda961c83b0fb25cd294cc49526054a5e24a9754a49f1794302924f2eb94a261fd83dc8b6f0a7433985b69b9b1a4c6e65251883e02ec238523b86d6147c3488495066e05bc28d97fb2ead47ae35886bd108620ec91d8b0a8d8714ec2f4928926290c4e36183128f5318f431886370c7e1ea22d4c5430a8216a23bdc36b0ef647ac31a94aea3d74974317877aa38b607cb3996c8a35b178c35e4b938dfa214c3f192d906d62e4a861c5830afa0e6cb6e50b990a25e92801c2ab04920cba778d61f2675394612782e905ca08ac9f44e1b875e13226f4d1dd0fb2125428f97f920b1373630492509b271b1c9fa86269ab3125428f91ea9a33104cb604ccb810a00ba36fc60f06da1b7a5edc335061916d632086390c660ce41b585b52aba5b0c35e49b1836e022c0dd4685b02e27ec1a88d588907120cae34683849e01a401f803d00ce5c6a33fd0b90b063bc42be45b184425c62185c345053d0b7e26b92bb079211bc09542d59b9e10546e6424f85aa093c342830b0cfe16c416f801327762f6c4d8467f8c8a19fc12782df0b621a149d8830b05aa1a0c0098d050b2a0e546768b9f8a3a330a4d8c68d09ee479cab8858919f50e263f6972c861716c44d8830b0d0a0b7c12782d50cca19141c48ccb0bd2004cabc93390bfa2e7c2ca94ac999726c42d8838906161a1416f824f05aa19fc68285e10b2a1814313801310264ce464e8cc324fe33b42b589e4973f326465f8b9f19d10e261c482d5278e210c3f685b106161a1416f824f0c8a004cb799247155d0e262d886450712491c66549b199ba0b541278d19061618144d8430b87120c2c66e85b126a62f121c4c3890d090c2e18586850b620b7c33f801319c24d4c5e4430b8b621a1418582df0026335c9a98bbe86171a1416f801305aa1a149e3883b0fb2210424986ab049e17842d886650c8a47fc6c99445248e4eec5dc8bc3176a5dd4bb3830b2689364e34285b105be55ec53b472b80921caa5cfc23f173d2c66bb38810903f16244134685903e1a1464792c50b62093c16a86850c8a2c64a228aa4963317a419c96131632333a1cad3bb07292ff6320851a97c71a341e2860914d52c662ca88430fda5b5c5dd4a31a7664a84961481f903e2c6451885b105aa1a1432285e90d5614ec5108de506a24c544218ae92b0a368420991f317012c66342867f1bfa28c633f868519a6207c127860505aa26c62ca86652959207e3428bbb0b621914a1445b18b621a1416f8cd48ebf180c3af46d58d625f4a2d8c5b105be19fc58c82d5278e28c4332881f0daa52b240fc5b105be2c4a36aca31103e093c42087eb0daa479c16f89b10c063314671941d1a01207e2d882df103e17fc589481f9462199416f94ad1a0d1b5616a85e91462210c3f6881f05be365c36a8d930bfe189a410c5e929364f1a40fc81f248916c616f8d0705aa2ff49e3884317c60b541278bfd104217a451882df0cca32cc6f48cc5283a0c2468085b1179537a63f6979297c70b7c5f18ce297fb19fc16f8d0c97c70b7c33f8d0d05aa093c51891e717b7615c4164b1f8bb610f2518c24f05aa16544d8c2df1a0d237632586450a1204d4276480d8d1a4e4a3f8c0db051f09cc14746db834259e236ac2df19661a1465193bb07130b7c00943158d122f6a183c58910190b7e12782df05aa19fc5598b1f155d0b7e16f8a31049e1fc416a85e90daa1a24332833906d61fdc98a93ad19ce210430687eb275e32e216fca310fe20b5436a82df0db614849e3883b060e0ce41b5829f13a90c1e127868905be0b549e388410fd60c5433286db0a424ebc184836b09264f1c42087c30546211c37f883b23ba210c3d587150bd256b418388dd19560ce41d28bfd2d2e4f7c256859b07110c5616a853b0bd2093c16f8493278e) (ReplayFast.packedGroup 6 0x216c97a87d300663c5442b8ed929163b3442c97aa90b7028403e807f1cee5d6c75448599cbe150c7448ebb05a653f477a8ec104a2269242bc5030086397c3e98f151e02024c2a085451dfa10041dd842310ae39dcbe18edc90af034401985430a8e01f4388820d0426089475d94de8fa715042a28efd08020eec2118543247a3c3422487171ced140e78880931e163bf42a085450b8e010c2ea844307760fe41f183bf094a13ec0a9850309fa1f4c42b80d51cc200cc781804b257a087c10e8eef29fa3b0a42bcefd0a8215142e385d508860eec2028f188a073bf42a085450b8e010c2ea844307760fe42814593abd2282a281cf03099e3c5a021c0931dfa02c4021811b81aa3c2a021cf2f1e3256f477e865d0c92010c262967b00e2024cb1a80f39d56060c745404382363cbc77e80b1012617342ea80f32eb6530c66595b1094a014c27795e708d6108c0218e7b074e3c1448d404380a6332c74a948f0a06215c02187bf0fae11fc7848eff1d26134c27e40438086150442d85890b26216402d485b808615042a1895b10b6166c02d48578a82150c2ca858d12b5140e0298ccb1d2a523c42b87bf0fae140c7848e771e02113c23d48578baa1734029846b00a2010c6658e95291e150c74d8ec700b6215c42d8e6f1d953a6e6658e950a82151cb67928c81e73a6c17e8e9b01260b4c0798eab030e3bda079cf2f2bca3a6ca7e8f2f2b7a03ca74cc04f2fa503ce77e80b1291e024c02085470a8a3c5474c8153009e03e4079802f010639ea74dcefd01623cbca478093008215042a385451d764be474d95bd009e03e4757802f010639ec07996cf1dc54be697c80931d763bf40588f2f291e3aac0c38f191dde3bdc770821f05ba4cec7618083052200dc73c825f008a4ffa97cc11b024e56a425292f89d373a6caf252f981263aec77e80b11e5e523c2a0854703f2514a74dd5bd1d33024c77e85431d363a6497c84cd23dd046e77e80b11e5e523c020865d0a82151c2a2864900ea01cc02f806d028259ec1dd9803094a131408d95a926ee07dca29cf192b964a367888ec328a63a5a797cefd080a3c1e2d482311dc13ba60688e589db35d5478083f71e0d3a560a981451d293b2626987089cdf39bc2278ed89d7f012c0248ec89d77054c0a88ee881e701140498efd0a8603cc0e2825f0e7a1d0c97d9493089248f479792bd006e3afcb0e8eba9e5f084c9468eb681e703cc79751e981aa57d286ac44f0e893c3e01a80371cfd3a667578f0f1d3643541d3cf152bfe3c1a049cefd1e3a3acc8f48093074e0364328865d0a86072c0d281a10a5a14ac27691ef1d32523c2ea85410b8e1514a8c8443077e1294b3094e7a9ce57742c685891c1d598678a8eaf29f23a6a049c0931cf153e607a9286a3d3024c73c8efd23d253e2b17c65d0c921312a7cc4050a8215141dd85d50b8e546422151e9aff23aca786c45f24793c16787844f1e0d3bee2e685d508d91ede0a1983689f719742a085450c920efc1dd840309890dbe06f96888127024c75940af819e150c91e8449012b11ec05787b68127024c77e836f015601042ea85410b8e150c2a284fb247a3bec03183e30802100ca7c8095088603b407c83bf094a3a6478892871d2d3bee2e385d50a8215141dd97f908850e9e020865d0a82151403a807300be01b40b3967b074e0eea27dc5d50b9a02ac23885d50a82171c2a283f907761204221436f81563bf42e685d50a8602c41b7846d24790dbe049836e874f600c32e8649076213140af963302410dbe2ea8efd01621734055846b06de194432e8f171e0a59cc2748eab074e108c7818f0b1dfa15042a283bb080a0efc252961d0e321f4478885410a86133c6d58dad09f6162478c43a79e1a3bfc7808efb23d20e9a786cf0b2c3a1c743df83a71e213c1677e8f17016215042a28f0508060eec2118eab1e063c2c067961d0e3a1efcb174f058c9219742a08545098a0efc2118f111d563c0c78583a723d2587277dc0cf29250dbe0588543089248f478240b18a8215142009696812702ac77e85cd0baa150c0498eb31e1a0214b30846d247a3c143288f0d199619742a18efd0b9a175405580852cc211b491e84f3008202c478b8f0309aa3a5a058c5cd0baa02ac236865112363a2c78b8f0b1d2e203c56e872d03465b0c38d86ef1df6347c058836f2f313c3677e85d50cba15042e385450c9253e4b3d83bb098a14a42214f05afae3c342278f04904319bc4104e999d325fec26784d11d215fee78084d51d29332e02781011995024e78b8efd1d66024cbfcc52d1e39024e2ea80ab0b9a150c236923d2fae59cc32e86510a8648f427480fb008215042e385470a8a3c4478184cf1b5a246c9398093077601dc2028f190ace083476757d788a2114c77f55d187fa59e2277c6510cba013c02984eea8a7514cae857d381f249caaf4c5410a8657a2a98d53101455d6e026975aa513150c2a292889997151c2a2803b19955f0e11182732519586e13b961aaf57012410c8702801f003c38c57a781064ceabd2c21704011e463c89294abdb1624af652698c4e49a48d6579d8352072abccd5c50a8634042a08cf91e32162468557758a86151cb8dc22304194baeb8d80510b9a175c1b892eb2e354ffe9ff8f2eae37197cb8d576781b25a22badc03d0a8e151404580fb005d)) (q (ReplayFast.packedGroup 6 0x483419d858b12810cee47c833b1169006649e824f0c9a240c1b282470032005c9ba95fd065924f642f8717120e242449e88d09283217c49ed3b91199242648188ea920f00f4020849b0a0a131a448c9030e2e17a442f86d300d201ac44889090de616b48ea8907250a4ee449e85890b2a259c4a0943b124524f64ae891f127a1634bf68958921300fc02096b50b0a22544d98898920f25842ca896a920700f402084c309ea159caae885f0e2e17a4468841112062574c2c893c9207237c42f8dfb0a3e233238bc58b128e17a438b885e8e931804c2e47179a061804c2e89548bd3217c01e803b007e0104034806b0bd2243c8fc871712bd17a642f803f008201a403589530fc2242c2b396b50d02244c2d585e912124ee494189072fda240a351c689007a0104261858b09ea241c351874912111f8625286d300ce019401e803b0062007401f804100d201ac8fc84c3088e162c2398527090216b44ae893d07b21f847c990b723ae40548d591bb029603442cf962a92a7217c01e803b007e0104034806b0a92230438bc4c3088e162c29384810b5a1c4c96e91d68e271b4c3898716929f011c9b2494d854a1a0a437c9530b2a253a42fc85f10de23c247dc53b25fd21be43788fb288917a62ef85e90bc654e44ae492f8bc61b0248ec8e512370bc445649198cc21322480c339302923ee01e80411107191432984c88f2b3f943ca905a90bf217c47848779e6e3f7c0c28fd690c702f4b5396c890bf218c42f8019002e05fa42fc8fb10be53ac43b485f90be53ac441485f80ce01ac9a9850f007a00ec46684f7210640347c5818910bd23ee00988c890d323ec2b3890090cf23542b388ea90c723c430d8373048e019c032806900d653d490a828500ca01a414c485b8cd229aa42cc93d0a3e253a42bc9070a3e2422354d3850d511f864b28523123d1c5e49d852312391c4e389851f0a3a24ba389c94d0a422462381c3a523e1162e01e80410a0a130a2b3c67b30411536028804d0bb6174414644fb87f25752277c175055a5c12204c0dd07f6117cb0683da878f51b412782d882371acc35b836081e712d425e866281631fb4b9689ae815f13d4049c4730a5d01fe2f5854c80fb01f48cf844f233101f62298451232901ee068807f1dc2033472997c31cae397403d8e6500fa396c2b380430a82150cabe8e550a9633c203fcee100fe5e9c8f4407f819a39e403f807d88be01f203fcee100f63b84be1807f1d9e3c642b38f0280ff151c77085412d9e010c1d195bf0a82150c678407d8a861514b46407b88125aaa02cc393078d002e97a872100160282021cee100b23bf4021967309f6108cae384a5012613bc73080d100fe3c0c03e807b1d5501fe77e804300b239842e3967309f6175422180f30846150c91e8f0d08921c5c73c407d81263bf402180591cc20344201967309f65aac78c84ef029600d4079842307d601fc73c807d0e224bd4a6f97ab043e3b3cad08eee80ff3bf4021840300b25aac78c8e6109de571c252809300820134be195671d9e3c4c74b407ba9ee1c4c03f40599dfa02c4049811b2d523bf405880f3008659cc27d8423012601ec7438e7d0b16399c381871d25f61efc39e81c500b211ec057844f1d091c0e77e80432ce6150cb0e94932eae3a122c5c5470a825b3c77e80432ce601ec73f80b11d0e5aa478780f30806024c020865d0cbe013404197c3309649cc7408e830216012410a81512cf23a141f3950480f73bf407980432b8e1294049804100f60134041927301c303b4b00407bad5203842a385412d9e3bf405880f30086571c2528403012601042c587e10e0601ec3e98e8d0a8e1504b678efd008659cc070804108061f84b548e9d01623a9c32f864905ce17342ea854302ba59e403c846b0462088c74f8ea51d5e113c62c47d381e2580203dc09302963bf402195c7094a100c7388e6b1cea39b4734821b2cf239cc02583e700f51c0e77e80432b8e129438180928b17024c0a58efd0086571c252804f00a63c2c2c5870381de58022c5cefd008659cc27d842301263a4473483e721a9140e1f392bc89df3bf402196731d1503ce77e80432ce6024cada96a91dfa010cb3980f301250e9e06d961a83ef1c0c97a807f830a592a03dc18301e21c92021c07b0cba192477e8503080259ec26284a50126010c01980d1030a064c7888eab1dee054cbad96211cf23bbc022807f1e320fdc350821f25dd01fe77e850308023c1a021c0431cc101eeae285030086150c2a3807f00de03a4106807a80ff07dc770407b9cc23b1c04980431dd21f4c0a985410a8a3bf428184010776108c32e86492cf6131402085430066215cae691ef1db23afc38192f5014201f403d807f074e49cc07d8ea0874f013473c41f78fa6010c2a085432eea07dc027805309de21a443388631d1e0e9c269858b10b2396a0fbd7751dfa140c200967b0a8215141dd8043008207dc7308859aeea024c3e981530a82151477e850308020eec211865d0c9259ec26285430066034442b95cd23de3b6475f870325ea028403e807f1cf25d6c75548578126034401981531dfa010474c807b01424bd478c8ecf07ee5eaa0fbc65d0a82151c1098eb7300607da3e9c5031dfa10043e996ab1db91f4e32e86491dfa140c200967b098a15042a283bb0846010c72f809301a2) (q (ReplayFast.packedGroup 6 0xfb43cd40178032226c00b80311179005e00d801706720da447286670d060a6cb6298188077613c4094031929a005a00dc29311d5005e1498019003601a442b801700761614018896b1226162c4b085870ace25a2018c03b0b0a005c42b8031007e010401e806512165ad42b0855f120a19142e2957880cb005c01e890d00761654487403d807616142c5803d112a224c2ca8896807b00ec2c2858b003200f4451889f0b2a229201ec03b0b0a162c4568355046e1a8a01dc01900ca01a414b8017115a00c4033803f007600f448688950eb625741818d0323f20bc40358934807b00ec00c806500d20a5c00b88ad052600c4033803f007a244c44c875b12c247e4181897112720bc4035c013221500f6c3794da807700643fb88ad052622ac451889d0ce6180cac0888c803b3ec4890826321d9005e00e87f70032005c44e89230c0a0a4c49485ef115a00c401f804129b6210c3f686270b0a004c49289172de65ad448f401d8032019401d804100d2007414b885e803b019400c8069052e1fdc032806b0846123489a401790ae007400c8017114611d43018293115617bc456801b00d200f442187ed0c4a16142b3403d8bde536200ec019002e228c23a860311420a4c00c88ab2932229200bc03d04c20d9c105806500d61fdc211848d10ae005c00c80c30076007402094f507b601f42138f2d089a3c9a105c36710ae1fdc00c801b003a01a40358451089e098ca7a820b07b643d2130c859007a0a4c4b585ef10ae22b401d8041286623f4130845110fe0dd47be84272305098600b806500321fdc061826110ae0dd443f4261807601047dd84271e4900f642c88ad00ca01ac3fb8423091a005c00c80c300ce00f403486d504c23e5415d82fb1f69098642c829312d617bc45686730d56019403587f70846123443f886504c221a434f883b269521a600c806500d20a5c76d4865852625ac2f7806500d61fdc211848d10ae22b4a1988fd06ea461a36ac29312d617bc45686730d561844032806b0fee108c2468857002e0064061803f1d7a3e9443f934b108620ec3b586d504c223f41ba90da90b3019403587f70846123400c803f00d211d442c82972195216642c801900ca00f403482971fdd2166456801900ca01a415d8859052e440a42cc06700d20c0a220c5db08811fde3fb8857806223c23fbc29311d6237c456834b0ce60064a6d8841108e1fac37f87f7114a0bc4bcb838711420d9cbb947f7915a536c42386ff10861fb42f1806900ce0c0c1a5801900ca0a5c224803d00760104b6b954b07ea24747f591011ebe0e3c0c7842702961d123f0c4950a311a8e8fb88430eba4ca446a466fa2363dbc12890d28acf0824bbe43078cee50aa03ec07d1f823f0c2268fbe8527159c351803100d2019c032806b12ca2194183890b0b5a25744af801900760a4c449866f013e25642c68f6c860f1a8c2b3806900ca219400c8307007a566cc128933116e0a4cba046a380d201ac2b385ad0032019401f8041052644f4892854b2199170e35785c28cdf4eec183c56700620064032806900d61bc44b1897312da0a5c2d68595227900c63518567060e239434487f710a2213442a875d0efa1bfc1b6803112ba1f8433788fd2dce08fc44a833127a25bb443547e1806223943518307112a5e6c3f088b8806323943518567060e00c4c19885710d2224cbcd87e1116d215e18388e530660db434487f710aa1bfc426877d10a21d743518567102e22dcb738893066205cc43247f7af6a0c1a3f0c35b2dcd19be344830711fa22e4337833d10d51c4e0c4906a8d4700c4475466f853a52c22c5c03f00823b7a018c0310b1619bc351888e8cdf1994338866f10da24ca351c8df060e08dc2c585e30c0200ec020836d27660d3cb4997890fee210c239868711b6542cbc0458b860e0db446f858b11822394bd194348b1700c446443078032226a150c6f9235900c6252803d007600c400e803f008201a403582a1060e241c26187130b1647e422385ad08e6120429390b707b2475c8738f93202a46ac0a591bb043a0344b15458b807a010426184f505420c1c483871311be180401f890f0cce1a8c6fd85852d6a242a183c681049e0a8446f803d0082130c2c584f5060e1c4c3f088bb23ee225a3f0c6811bf61f8448547138076010442b93ad0e250c1e46f884110761fac8ee83070d1255c442c92b6860f237c300894720b22552150c8df05420c1c33297dc860f0a8446f8601060e6174bee866712a90c1e483934b0cce251a150c2a10d020c1c42187ed11be178c300895510de189a183c8df0c02617494282a10d02192c32288431006233428288c32fda13a41e188e511aa0c1c46d42a19076477446f8601120e2244150893a9123237c300985d119921b601f80410bee158a433c6010c4d217e89384271edd1ede300955a8e2f011c3db42a1a0b2234200cc8df00d2019c180885f003223944478667276620ec35c86d300ca180437982990db2442c45e894d1235006644788eb10ce0064034806705420ac418181e5007e0bc486b40198542079400c803d007e24dc43681131fd10a8647282a12dce22b2150c2a1115a0d6c45e42a180325fa4464885f0d060a6c1b582a111bd17a60b79072867712ac8d240199212006442f8717127a093c33285e9112217cca3886bd1076) (ReplayFast.packedGroup 6 0x3cc243bcf5110ed29ee4d7811314f53b7e0d494649dbb470c7c8842723511c4e3898f6e9db70a944e84ecb875600ba760c2a513a219544bd8ecb1d813b661b489ae9d9f168c1ff923d2e5d3b36b63824d004e0f62765c369288a26ba764c39724613b1e1d785609d8704ec0d94ec186d6279a75fc69113b13af624a937930793aee49c88b69d6f17943f687ab0852606c312468382ca039c34146c38826180c3614eaf849e5ee2754c0fb28bd3a9e0a484d30a01005e02680169d4b075c0f94ea18c9a19842604001808e0a2c98780010ded3a7e07795ce9d3b093c9e9462f86a2498441d862e909711d44254e9b83c200ba74cc1dd04193a5601595c09d27171c3644e9182de2b0a747c7f3159124ceb7a89329d1b036c03c4e89936205fa743c6012fc93a167c690850312403a741c7df0eba5d72740c051044e01e25f6c6050c0617fc5f642ad864e0ab40bc4e7f890e121403c4e718b921714026805308e1094688b90cf04a23daa72ace551ea6428c0ca8fe09cab39c40c88e548a9709442a58b449cfb02f4ad545c38682170a73dc5cb0b8a5cca73bc039006e00cc7ac4e7582de5f322f9d6312c6605fa2e1c2390be6170a13ec27d265e1772739c24f054a0d6cb3e4e71a58a3ff2737c2a703e939b606380c5004a01bc1044e6b8822146a734d23d29ad399e33184c10746010a732d1e52796513a72fc2ad02ea0ca272ec0fb02f1396e33487e50fd6153c3528e5783c60bb41714e559fc2064c79c4e53874a4d34a134d678d9a1b3c32694589a4708dc92744258c0208e41b583350db225aca5a881108491dee1a782390ef5332e116823305cd31661b5925d23ea513a613d4a318fe19e46f84c1f8c0e1804a0a4be381ca508a587c2e3054e0822585c3b907761a042624a718bca1fb421287f48f9f052428087cf00811ebe29e83c50f5d29ae27b807c949f08e4c0387810621269696881132f2118be36086bf0b5e18bc92548938fbe1f8c96c889292e70dd49f9497182de4d12187c641061d25b666e8293155d25ae11c86012f765caa4b4d5db2b4e00424b3c6f12a8e171437347a986d21ea2382c16f0e0925960b7870a92c708fc19c86050bc65e043c08843303218d48d647a9867247aa0eac22103a91c2e19c978b25b200fc42386330d7d112e900964284cb1ea411f86ab0bc6181436088431076211c3b287ed0fea483437f968504ca552cb96978b07160e1c067844b04321c2a4b0c6af2951257e090802903e52576878917e84af179c12b49418bde25024adc51d24952566019803704a52556200848c907f0ce41b5925d109a1df437c86bf0c6a20fa4a9c4750c410a8e01b8035054525361b49310928f071c0e48078928300cc01c842c85871b04921983c85471f0c3b782a30c820b0a12bc033006e095a49ec20f042201dc01683da8f631a4c1e286090a3a104c24a87b108a924ee0a4814f1fa5005e00b92e89273005c9754937802e5b0a49ac01730c10ed600b83b49267005cc1743ad802e0eb2494c0172849249600b92fc9247005ca42491f802e47ea244c0170911247600b96949237005cb4e4917802e4842489c0172789243e00b93c2921b005c904490b802e51fa484c0172665241e00b9334920b005c9484903802e4a6a47ec01724f923e600b929c91e3005c93948eb802e488a472c0172451237e00b921a805f005c0174079802e01e246dc1491d9123567b49131084e4492468c65d3002010a466c6b52f7d232600b840725b5230e0a3812a8c4317bc310488f8c0a223a281c04b0a05002e068800a878f058c1e345b78a3a4b2a19fc33f0b6d23063558c1e8d871aac361472b806e1caa3afc5e10ebd22f63348be291771b4cabc47518c021d4245cc6af161516c612785b08ce3060c33848b78d6e4f3245ac5d1218522b633993ce915719aca074483882e120a452c6d327a912c633a84b09147187458748a18bd6293a42fc66910bd13ce06e84f280b30f9402c489f869e5532018c3fd0061227610a9668894312849b7489b849e4f8a44cc24f27910b8e12782e285d3093c17442e5849e0b9244bc1a12b2105ce1a08172912b093c9c448938d62309a448c24f2409223e2f395548ee319b43b847618cd21d82446d67b244921fe34c8d2290df093c8f044798c0611e23b5c6ab0ed521b6127953c90d719a4ab445bd8d5e16f2253c6af094d21a6336952090cb179c12a485f8d125b8a002c1490009216601c962a90af0144afc48499ace010a3fbc017081608c4979476985ba5672003c42700121c440508007001a0062281c0d50a051d6e5388339069e297a2c5c3510b151c161a287688dab4adc42495368d470d6cad7401189024d5c234801129d11a7e1b18365063e0b9e12782e68d07005cb2240f382c603cc1e341f7806607da338c0cd0fa5162e1a5834f1329159e2f085e319ed05860b093968abf00cc0698704840b0734b058589040913ce22f80c086ab1adc152958a860701c403785aa85f702f430e837127150a4e00b861d0d320f5c2c1981f24a2081c94d9333026e13ca130c52315e1082e1f683f5233501f62918dfa80d7123420084c280d3127c0bc4067804e00ac0bf40658292051c8b04041829204b201fc78325b21bf442385190b661b0201ec39b2ca900c627094c500560f7200dc67126d65c8a00cc039084e)))) (q (q (ReplayFast.packedGroup 6 0xcf41ab8c9ca15f0d2c4fc4f3f862e3c8401c922f1fb642bc79f8047219142ae85580f281af15142ea80d6a1a71ad42a18695243242ae166902ca14b5804388509fa3de220a84ac2311d19407e0c98f4c9fbf429c7ab818d20b53b467ef8ed1203d2b4656890949e673ccc84f90ab06fe4292868c18f1f01432e17390caa19f021403450cbaa5e0d82864c0ef27b1430e39f88bca16f5df41ec802d0411426e0b19237299603ca846c37502f1420e042906d81f605fa835c8bd0dea40e681c90be931359d405248bd931626244c28981117a263a2c7d0630b1e42fa7c2c0d11f092ebe44186ee8e4b0c5c81b85a304163cec5d78a411eb21c947f94baf8b462ebc39fd0bf22fe0644808411994820c5c84d81c50e7e1c8408c8ff29faf3f5c8b342ad810a174c37086e5010658fc0dd82ad02f52ebe37783671762178c1a891ad1076211c90686ff070e1bd42788baf05e2513c64d4fa791f23e9a834c02d2c2a49e24dbca53136e28ec38589f6a0c7418cba2819303223cf2831cfe52eb23d5a821c375037540e68bf81931f1d36162ca858d1b0922be85f9087030640421cdd3a307350c5e18b88ae94832904add5029a0522ac281bc3fd07bd40ce0ae8f24a05b058c9b850298b1a2ab2813d4f50c36570a771c6f51dc53fbe7f790be940f534421e439b8d6a5df42bd839b0af127f6223916311aa282c5038a01140a22f44fe50238752404201dc03b0c5140867cb818f1e5502868b180a0a03b14ac84b501bac7e06ea806cfdd0dea3fbe8c7838322cd3f7637a90be914702f44514fc3a23e0e0c84c4fab8bc23eaa451c61d08d211b4029841d1206228c10383dc9f5719a4a9a95709c371a0470d46c384720d0c3614fa78d02386c01742bba19243f415d8fec9f4319f42644f95805e23e41d04f8b87e20fac8ca4f339e6645341c091449ee30574b1f4c7f85764572620cf8b21352ebe5d78c7f108620ec3f6920d2f16325cb6d8c4098ff4c54b098c7e9e87424c886838321f92dae2f185e716d539162f195751e852ec6722974f1c792ebe5d7859517613d0e33991ac9e77012c02480451f4d2026114971505211c7e2058808807300d401c80331e7507660f981d91fdd163e7f9871f20650f967908faa8417163c10591b107ca4682799c383070a45b248ac14502a2410a457cfa11f9a051c7ee47179e421c5c7ed46a98746010cb1693aa81af0f74ab24007800e00260a28151207d001e00383ed2249001e79080090d52001c06b8f428d5341b481c95031ee10026790844711aa002448a89110d5222ba76ac035006e00cc79942afaefa0abc90c4eb988d20ff47df4e598086396476a8ee30a963ae271dc08b08d90d7e71d835f1f260e0c1c090fc9c770d7c87f8c3928e24432582d22f1fb642547ca8f4e94c3235453046f58dea2c242c68b0484170f9c105458f8b2e16742c78e3a9f833f047e148d18c92234237ac5950de924663268918963f172c58f4feb821623c27f0d17301af035402381452cce596a041c0d701063c24a5c4f9981ae020ca5c80c31f62511208cd4cd02313e4e849909128e230e256bc0471f312b467f0910294c32b54568858d14c22b5456b8a8f0bce1aa238bcf930e2d3f3e2d585a3045a555a7dfc6191edb11b4234841d07b9140e06a81c50e821d0c383850304153d9e0238fce9ec7114c8aa47d3a9ea186c9bd427b84f60a423cdcf591f551c7ea6680ef0e3e580439380d5101e44a426a91328e233fac1c28fec82333eec08c431782963db2050cff10fa64192006c6b50dc60c5c331400982a223547b1803900121e6c3a08711001a3efc0508f669ec73d8c0fb90629f2b11cc0698f949fdf151c3314fe98436087c8684fe1870a444a7ebc38522310e6e1cd83d88e2f42bc38b90209fa313ec1cb94609f9f012c024902c9f3301240228f989f87435c10e91669f83086c10f90e29f7f054406a81c480a3014411180789f773eec81382bd206d3eee15c82bb205109162e5824528313eae7ed908d213608647ca4fa1829a052c0a1901c9ed705a4180c22506013d962cf85990b2238ea746c04d1d193d560e697a49e8303d4b034f298196034c7d5422f845208bc1704e9f8296046438f87271d3e03441d44e9f9e823dac7b284d51d3d3c8679080d101aa3d9a790cf4f01a64252066c0cd1e52034c0678f209e533d540658fa0819b034406a80cd1e513ec637986e3036d3e9647c84c902163b2a7cad0951f27426c80d83f50e2d3e2e884838322413df60568f969edb05440a28fce9ebf0ddc0dd479d89aa1e727acd4971f3a3eaa7a9c1b51e4a06e2338c229045e0b9a316d09b1fe63ec433890688c5718b42d7862a9ea3178c33392689e73093c66592190b553cde026808d03ae23e2783c14b1e0d3cc62d593eb00f13cbe02983f900f13cb607a95d69e4f008c09d4f258d6a04ec371951a9e2b05a4b1f4f13a9c608ac17443a982960ea408c4f0fa7520f641cec39d09913c26a2280c291b7011c46d4f07829e050c8114153828a054c7e84f0580c207d2780c15d02751e8e227961d0f46016277fc1b1281511be23790e904324422237c217043e43b202bc4d300ae11bc1e54efd84e6088c1044ef5a80e00ba777c67b0bea49dc9b0481990ee064c40c46a98cce0d2c17886a92c252656a3a89bd066a2652774c18b031a) (ReplayFast.packedGroup 6 0x3437092170f2e0a4412388088337485c74c82e6803300640cd84bb03b9066e00c819b27463b440eec527088d066e00c85d70562129481b850d0a4e142c29586f1088e0edcb52819b20c629040ee94f11e42408c85f41dda0c639bc17082e5045e0884154813b1fae0f920cdd03729f60d8c15283750f325ae40ba81772c7e3b2c821819b05a23dac0f0419b85ce52743cb40b1a04e0b9a00cc5d7049e08ac25a86f116d600642c2819b0d2a184c86994f52432511427883670536077476d88232ede0c34058878083bb082c14891148337006437885d7045612d40b1888b0a56142c08e84bb0a4e093c81b94e50b561c7c2d1924100c2084c113972f0b92172c1d0819b2a860b8c29f82c703ba082e19b8351069a2d7a0eecf21094a424c0e088d5221e2164888419b859a0d8c0f08375136200ba00cc5d7045612d40b1888b0de214ac285811d049e1ad40ee801905a60b5c164947b29e2066c10586e31cb2198a105d78d2dee0b3a0eec50b096a093c35a85430d2a5df490c8899288a0ea40ee85fb1d9a0e6a00cc0190bae08ac0b1888b0de214ac28584bb0a4e40dc0cd820b2a86511414884ff14823cea27fcad120722ec41a888d52222445c2268ca0859f26c40bf81b6841708ac29586f10032175c2858163096a222c0cd824f0d6a0b3c10586e309fe3ac4331420b837652748a6903917620d447a1419b823a12ec12786b52e5e0ea42e586e31f6248d474440198de22dac2eb822b096a058c445852b023a12ec0868527049e129435a833105ba434c1b18e770ac240dc1ba9043041617ecb5c89b1036e23c40b590ab0dc244a41c8879705225c4c3f8825f04263d9c00c8a41217e24542818f852cb900667f78bb10d82211439c81970336070c0e0801922ba0e0c8c34019aa0200643a790f321ba3d548a844ffaafa426a1d4c4bb0a82426cb5a422b8bae093c46884ff04560ddc81983a90ab208cca71455985c20b942ab8918875314ac29382911e42418c2eb86f1056212942ac8f6b07ca0ea47f845598522418c17282c79db65dbc88a422b89fe175ca7a822b29ca1c7c170422b8a5613fc2eb855904561954789422b8bae149c29584ff09ea53d42ac88d1049e1ad4a2286ef052217142e99235058e1aa4264891905d208aca0c80252c4627f2354c6b529a251ec15497d521d90b1e127855d26c612cc163455985ca195462044ff8de214ac28585d7049e1ad41b182a506ea53d4b5c84ff05a253942ac8e8d0dc2220ca3d86a906423c9a746c6f106c614ac1ba84ff09e2174c3cc8f1528f643b270dd135212d15661ba855d1d8e172c3cc8f6b02ea05dc74d44ff8de20d8c1ba85d7049e142c29586b50ab2386c32986e111066044354802b064213fc0db4e1b86c60dd4620d44514c30a443cb45598de20d8c1ba94f50bae0a94173871f0a565ae4127850b11a2143435a81f103de298432986e11106386c2ac91291ea63a343cb4a6186c60a941738f051d5e05dc47c45d78d6a31040b19221024200ac07e96410a56142c37883650bae03cc37182fd14c1175e2a085d72b6656f4b52832d132a3be2530cc410976149c22386f10a163e9c25a84bd02c6048407e921909ea3ccc9208a609e671bc41b28c4102c6048407e84bb0a4e111c7d3852b096a12f490c8ff712fe3cca7fbc365205240e27d3cc41097a058cad492210d6a14ac37881b706ca3ec41bb902d05223e4e17e8eb0916b567445a4ed1a7520edc9cf4c418de231042958ed109ea0d94293850b20c6111c9d483b7273e22f2620c6f10a563b441b285270a16111c83193a9076e5a949cf8a4105fa310414892a506ee26548b890a907064522620c2fd18823f5c1ba8f929da30bf4768852b0de20d948318fa705220ddc4bd4fa78a561bc41b290631f4e149c4bf8ad09f4f3b4429586f106ca418c1ba8ed5932a4452768c2fd0de214ac1b2906329ea142c2938f3322aa0a4492092a5132a3b444bfc98108ea25fa768c2910c361bbc441865529ea40dc831850b0a1a129435a8ed1027603b485380d52c023ff41c18ff69da35ae483184a5062e06ec4d897130fe2580c10982291ece3b4435481e11daa03547d3965d01da0fd4b009000a2db418c4bd51558a561e5a005c00b2cc945365208c409e4f0dd495781b9036e030c0ae8f26a28b092c06151359ed2063c7f8512986425a7c2ee51278b8e175421e4f959ee2410a737ce6f05c926ae2c589ab068e2732765c8fd1d963e5277ad5991cbe3bd2737ce6f05c1448685a917903263e0a88fd097222744540c98f68a1d70c6c1b150cb84c643aa782c3631e0a175c3cc4f0586c60d9415290030f322264a6890cb0b96244c9b18f04a11b1ad4084908d0ff53fae32f865d1fd544360c5905a9f3b246c17240e181c21c4279dcfd7212d1e6e79d846f15a23e7418b879b2cba00d438851038d1a1a2c66d4a1d8026275a50dc6f10da6004c5088a1b144628944ff8667261a2872880c163298543d60098aa49f17140c7c5965ca1c701dc87150f180c6017c28750ed8c361b9430c978ca1d30a9c17350e7881616ac871c0730a1d436e0098d64a1ab004c4c150b782d2568ca714fd5a9ba51342874f47a74642dc2bd41d99d5e0762774d31f1fb2061479e48778bc60b0a40cc81910ee3ba47a38fd49e7f0cdc1a88ac68e2f48bc79f8716a193)) (q (ReplayFast.packedGroup 6 0x6dc7d8804d017602f41ba829106c62064003844726ba4d5c1d594d123de246c33f82fd132a0aec4dd40078a561bc400681b706ea0d8c40c81b5009a143428580b500f2084c05e82910176234429384a50d6a001c127868109720bf44ca89bb0bf607d48538ad129821c4412681d71fc23eea003c6f10a5600340db837506c620640da80bd05220134286850b016a01e405d8fb111a2149c30c86b5000e17242fd846701c22464264901711f216840f696b481c33c8425286b50aa612cca6883af23de58a448d8225055e038458240078de22dac295800d036e0dd41b18819036a0134286850b016a01e410980bd052202ec7d888d10a4e129430c86b509ea046448c84c92b2a127447c81f52982619c79b81db05d215f417e89950b0a429c0038ad083eb2064b52939f1482163a08cc363103206d405e829111a2046476a41df882e17e42214119836a02f402684b329a224740da804d01763fac33181df0bb902167c7818d22fd0036006852b21e2438cb02811902c601e49d1840b08060214a6195310de21b4c093824f04e2088486d824505ba1582042c11902c60034b0286f10a56530c09195ef1f62008c042411982320ab4a8c81f502334fec08c42ad801a581429581f501d758d4051802301d507d608c815d2c7e149c00690e321e2581408c815d00f2100c22386f10a56286c793836320c504660fa800d2c0a438c14c852b055a04649ac81af216e1e5a170c3630d3e091c81342ad801a5814b1a90e305321bc429585270da6102cb2990e70b5a16a4a7a86130d2a43ac83182e1088e00642fb8555211904660fa811924f259042bd811903ea0034b02963521c60a642958e1b044104660fa800d2c0a58d487182990de214ac29386b50da606ec82186e321d642dc83182ad081616b417081190aaa111a170c01315a2284423a89fe855b07d400696052c6a14ac37881bb21d6418c85b8f5f21c60a6429386d31e8e40dc107801315a2284423b879a84e3004c56d8a6515da2bac30186672b0107d60fa800d04571b4c87a4221931626144c18981271e263a0fac00d2c0a1bc429585271f623c9c0da808506c63e6440c8a1b088e100c00c41dd831e06447b04119888e571c2018109003205fa064c5cb08810286ae39126810b3c240da4019888e009c20d93d6801b0064a8c80a102c6222c0069677010a03ec0bc904302fd00360508163096a222c25e80192a321ad4006852b036a04642a193a30d2a486484d902d0de20a9406491f9273e5904013933b04e10466050816311160064a8c852b036a003427a80c9061a4d247ee86f5117a45fc0c3908681930034050816311160064a8c80a728ce453c01181b50de204841678270801b028425d84bd0a4e1ad40068b1f224e42ac32a86e3065e1bc41b1400d814212d425e90d302c6222c25d80192a3202a40539467229e0c0c0118087036a1bc4090836305ba1e64b5a8ee30019028600c85270a1608ac0ee80a12c6a01bc064869529ea08841cd9439273e5df48349640819302842868019045614acb1f9635019201bcb5481dd094a0c349a482ad2db251ec0fa81190dea1cfa156c1dd061a4d24050850d003208ac29582ad2c7e58d403796a9010a05ac46886f12a32149c25286b51f2a06ec7af817f0dc651ec10780ed020e0424737846f29a2199439240a183ba08ac28580190a4e0b8434a822101420e6ca1c939f00de51ccb20439ba3f222d495540a185c214ac00c84a50af6590401380a326760324050909685c30b840ee822b0a5613d418693490dea430a186c71f2ce10b86468852b0a1a0064a8c84a501d606e47a9802b0052008c1bb86812c82028c99d96c70b4e458c520862c859f0a94c20422b91a21bc400c85270d6a0d8c1b282a503ba08ac8758321059e10cc5d742cf8d6a17142e886e1140d08ae0ee850b0de20d941278f0f06c60a94468852b0a1a0064a8c84f51ea64abc11586950c26160c9cf94c923f108ae1158ccb0b5508ae9a488bd0dea22ba0eec52b00321294b7f80a9229e0324050901c81d73c040da401983ba006407585d7097612d4295824f09ea08ac16b82c9243253942b0906a845703ac0ee80190bae12d4295822b0a861a5444c817b058f25ec122cfdf045f0b1c7bc818520e908ae07581dd0a1612ec00c852b0bae08bc14892410c3608ac3719543242e08a412288088457142c920822a845f03ac0ee86f10032175c25a822f0e3e168caa1853f04e10b1e0c3901e84e31d6c88a422f8a5608bc3718796845f03ac0ee80190a56175c115c24f0d6a13d41d4906a83bb03ac25a85d7049e434c25d82dd05a60064295850b03ba1b8c3cb92410ac240320eec6f106c603ac2eb824f0d6a42aca1482911dc103ae07581dd0bae088630986952746093c787857b0b061564a3d88e481d7077430986952746175c12794f51e1e03ac2c18271052103ae0ee85d7003253d430986952746149c295824f1e1e15ec9cf85830b4214343788f3106c603ac1b98e6c83bb0064295916d0a1a0774af180190a56149c0ee94e50bae4fec81b82b1094a3dac70d83e51d3e3fc20eec5d70de20d8c152801927f640dc293852b0562129418b82e70e3e077401c888328520a4490b8f2108de3d9c3cb90eb22c61c5c2818f8b238107762eb86f106c60a94173824f11a214ac35a84b329a2) (q (ReplayFast.packedGroup 6 0x1584b0290e3053108860eb85d7000e567c2b085590442163c9dd832d0741163e00385610ab2163a110c221210616a22acc5590baf175c00393bb0ac20cb42c783a129d60a422ebc1d7000e567c25d8529277640dc2528edd238641548e991b7235211343ce45a9a9d65dea25ecea32a0d11ae25e91ae874f10dc4aa435fa27a11ac7b4432d881649020ebc5a9000e0cb49b681d7000e16a4b5b8534865b075c2b096a9074e154c2d4800727760d7c27a832c874f16a400385610b4e14d2196d3bb065a04141d345a983ae156606f81670aa6072a238d3bb0b5258da110d4eb06ea08848214277aa3206d2110d6372bc1075e27a800703ae4eec1af85530ab25c5c29a848127760e9c11041d7800e154c2b081d70ab209dc7ea92b902f6041c4bd4277ac6e47fc13b93bb0b52101c44191ef23fe4eecb6986450c3211c42e4962d0aba16b611492748b533ae413bc2770521169e20396988b1f14d428596988ac3001c89f41d78ab2154c00384f52776075a281c5030dd515660b38553000e141c89f41698ab205a4172455985ca4e0c17445558a5206a475c4553800e152ea7597008a7f0dd492385038dda1954a2044ff8bc65a448d644c98822006a0b8c30502e112f62298fc68973422480981891f2112ce989947888d74454866854b2249110627d962d08d5075eb8b81d6883b034c0678f2287cb109c42c43a9897660aa1d3d34911790e869a481f486bf102c87385ab045a59c2196c10504410c36bb78999069e27e2170d09d0706442a163c18903163de215dc5c5301d0abea3a834d16510ab613b91fc84e3446c84e8385221509268609181030e42220fac6f523a9042e32a810a83af26044bf8987130a1ec44c54109a1be31fc80441079dd21e52082d0132182060c84440ff9f5a432c88e40eb8f320d8a06bd0091f06062483e400d83c23b2a003c52701ae03ac0b194c3001a035c07581630de25814003852b024e048ca98824f004603fc07e92191d7202fc957810881af149c00680eb000e14ac25a84bd0d6a041c28580d70dc607d432f90ab01c20b1a06bc0eb020e1bc4285800d097a12ec0b180070c3253d437780d7020a075c2d1937f0e3e0d8cb9795430b920484233802b30cd041600680eb020e038437880070a560414084c363058d041600680eb020e142ca7a80d7000e14ac9578291020a1e5a083c00d096a12f40b180070c3203ec910817b262e5b6493c8179054a240c045921930ce11aa075c52701d6001c0bd81072c0a001c07590e305321bc485b8109270e0dcc17092a4821300340839605000e03ac295931b1d7252fca7a831b22d9041e00380eb001a14ac37888d102f65b64124808b00d2041c37190eb06e60e9c0848899270e1a0417e806f041250e484b977d0dea3f5a083c0eb001a001c124808b02f2041c034861902f65b6493c86f10a1614aca7a86ef30ce19149ab8467302217242ed928f064e0d9479c855d1012093616887968493003407580070de203842958eb929ea43ac8b641f58d6a198c90c80d68213186435a88d102125b6498b81dd82f2240c71d41db863a092c1248fa481d71bc4003800d01d6149c14892af06c614ac070881912f5075e95786190d6a53d4ba88eb90606172c41c41058c321ad4a3d8f6b2efa3ae441c80bf0b92009cc3440eb800e14ac8b1897a819b0d941964007819a058c08294c3000d033629381db06ee0a4400680eb0a56001c37890eb20c60dd40d7861908da17242ea81d7049e03320edc1050a56438cb0290b705321e5a0c9c1db03ba3cd40c98fec83b7424c7a781951fb50416293800d000e041407d81db0c3206bc1ba846d083e05fa0edc00d000e03ac29581050976111c28580fb11460a44530962111aa447c4e94119ac421e5a082c007001a041420b811883af186435a96a11ee23ae40dd869521190416006800702321bc408241198c32119c23681af29ea427c3774105801a001c468850d0a162dac30c852b01d63dc40b586b509ea172420e810508c6619c0dd90431ebe1a541b390eb0ff6418c332824f13a226544dd89b7053a4e9ca4f8e64820b10742ed85c90c325bd4234804d035e02f403c86ef0c8a195432998112c1204140f882e6820b0a441b2832706bd001e003800d01d75464070852901c603aa070d5190c3211b498d841f014d001e07080070a56003435a95ef036a06dc05e86e305223b841e340e18de2149c35a800d0c32001c082852b01c2438cb0290b72b4a0a6423481b10f2d041622394fb082e100c446839708cd0386295800d036e0dd41b18819036a02f4148804d000e186485b80cd05ca247423389d32c9a2352066c3631da9001e295800d0d6a142c28685270de2001c25d84bd111606d40db8fb1009a02d405d80bd06ea01e4148836304260914066811d11e203cc1648edb15a25dbc8538fe1208903367c9902c800f149c286800d0c32001c09d81050206033422393570972486401840cd8a56003429386f10a1a001c09d802b020a040c070881901da129430c81190c8a093cb0b944509e20bf44ca81b10522429c06690a4823314ac00685270a1a001c09d802b020a040c02788d10c323d4c7929219302202d405e9867076a0a4423385c92c121e5a070c61906ca0d8c12783752ea248642ed9868800f234437885270a56003430c86b5036a) (ReplayFast.packedGroup 6 0x3ad466d4623868a188c5f68479104e22e475a8bfe9173178cb0988430fda199c1b491eb0d3a3812413c345129225141328c028c47184c34a89631779135e7038965180111e65f68db11d6a36b2189c0f704c9090e12183131a8e340c692983d06a23542189c5e306a232341618c928487256c1218d03197e33a41a28312848711e4121837729ea0d1433391ad10761f6442187ed0bc61a7426b4243868a199c8d6883b241a210c3f685e30486209c311978f1771209e1a28667235a210c40185e30586080c4a888d904ca302a311cbe91b721634b9645918b1a507c26785688487184c34a85e3068a090c1618963177d11e61a284791e01135e673983d197911e63ec8ceb307a330223bc34511c6239c1328bc688ab2fb46cf8eb51b45090e4b18bb8815b0f1430486930a7a125428e84131e0a1f7c3ee87b310061f2c22b845508f2209c26b84db0c4611dc2c896af1172234438c824301593c26c1e8d518dfa2114a284d4b8a5e07244aa4d29a4164ada4adc95b19c633846948e071a7a36bc1a288249a53178c6948d392506347a694c345196e209466b495b92b634343428d291a56354c2f182c31a9934a63428cc51a5238d468183138a3a199c1894d298bc60b0c677495b92b63c246948d511aaa148c95b884d24fe60f46a54f09866e4b945c9923b19d9256e784895b0bc61804c28905924e234824adcd251a8e0d444ad4f0986d60d1434894131d3e36ec306883e9d3f3a7c92f4f058a3a3b3247dc84d0df254ea159c7eb0cda17842ca82b311f53c0641d892e92b71a44306895a9df3178c49782c3107633148ee97c892c70da44b14ee9882614f491c4ee38a3a104c77144cb8a3a132a771c51b260e080a189c83106253b6e0b7830f861e5d92189c16f2d7e0c4a40dc4950a3a206c98143138d7a20ec3ec816f0a2e14542e0864106253b563c08613114509961b4826490371bf49a1442ba566206c2154ed188264934c1e4ebb893a4f9a04ac0cf0129207620b8eba8bdb16542f64759902620743be87590dfe05ca4b8c16f12e116fe35885be9d9b05bc94b4ecb892a5faa73bc6511ced3b1e0fe8dcc9d834c5435e85f116893ad62c68f508baf175c85947db88261f6a758c4ef024103268f780c89d5f42d483e81851f053a9e1b08182934b0a744d2944e8dbb0dacadb86dc8dbf1b7cbdb983492e34c244b84385870a42620c8c19123013a9680d81b89d1b19847464ea38bb65d42175cfe905d6442274fc5e328d50e76c3391ef07390e161c291169d37052c7838fe284bb0ffc12e8e809d3323e494f4e9385e22ac2746c913065d3a26c1c929e9cef192432f865d1ccd0e0688e8381212d060644d81811f3939be261840127dd39b61fb83f323810e161c291069cd7567c0c14e65a45642c26f4cde910550efe26783e90a010a2e24a8e6a80070f041df80772c1d000614580010dee1c6400194909cb3038c72c96b69cc73b041724e59a78210c271dd1cb20aa134c8db4d93ab3a3a94b644d8f8ca613026c2d16523a21a848e34191a18206448094d6b81c652fa665c071305931fe344952d0d49310633486a4975f1804be5851a96bf5ed45e94b299ad605845c34b1f8c025f32576c41115d92c1655e8af715960584533477b8bc618043bd430d8be21dea105c20b06192bb629d85e11e950226a8c80a72d6e02242364aeb9d6a06147314adba0423e8a532c36d23be5ed23add8450eb51dfe344836b053a1dfc8f24a1b87ce0fb48cb4a11a12e03447b44a0785e230a24ffc04d00a611a2257c493095d27f68db952921f526de1b8829093630dd4c184999aa32262e0dd831b0369260e1b49818904b4a0435f883b0fb24774412497fa8ce3e42492c5e12ac109e62f1926b125d09b613682790bb900ee2f1803a85570a4413d920e854f0aac153835c8e271c4c7fa49199206499248ac417265511bea8c963503790bae10e821f08de0bac86348f1882e5592472cb112e2d196e32d80f291ab199ca56485b8d16216a32dc64d0cb508869fb822091a31abca1648bd87d23a9a45dc6d3276110962f3972c854719e415141618bca109207ec0fd02c109862908260916b0854a5d48af8d2e22ea31dc3390c75050e0a1950c897b037c25e41538d023b1a0a5c14b02a50b7e32082de91471814bc0488d8cf6364a445c14930752166014892484334cc42464205843208120fbc0d103ed208e2ff94989033061473047b1ac3e028a3cec6491d251e6e06b845103ad1e5633391ac88973e448098fcb20aa112c40742e185c2448a3adc4691df61372392c6b728411c5e00195ce8d53176c0f089028cb7196c32f90aa84eb09d42a7462d8d02549a2fdd1bf1f1a109c8d245d7a1a2401a2d6c36d176d16a67e19106874336141d0458fae7e163c290851f1b61163e6de85231c11158692f926710cd1566a8c832c8aab567c0da4553a2fa42140c390bc8307060c2a98fe5030e3f622a9c183032244320c1cfff214e060c83a4403a10a403c0c190bc865b3e34842818521790886a648211054e0b8a0fdc5e10bce2d120face6f03f5075e7cb8f2b03123e6a003c0070442075c0b1832d0a1e100c9dd90e723fe191430c93df0b92156cb1b96b30aaa07d2238d0c11f220614844432d8aa608840eb84bb000e4eec2b0832d08e207d42d696b48743363c6c442218442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4469f87830f6e2d5a3c1c5850b2a4d2469d456b8bce165431343118826180cb8142438826180c1218d571a36350c23a983d0fbe1fb475b875f1a9d090e20986030a42218c36b88512e061fb420986031a1e34fc23a875f1d6e34ea056c03d04861bc4a758311015a1e0c6678ce902de15ac3f192d9066e5e2c5e24783997e02b637893bb29d62fb43c180ad0f0a05bc2b58413112615ac3f192d90fbe200c0b78817168e080c5a0481797f22f1a3c2cceb19ce4e3c66b40ad9992231c66380ad19991e0e37894eb196a32e43c1982517721e146504783977230a440b8cc086231bc49dd94eb0cfa551c4b3959b2c3217142ef865306621bb41b388d3000e32fc674816f11f60c443c0878311a21bf47828e1491f708e411f8b2291a713046a58532919f3b4c6f58de1170a35a424a884a8e7716547d5433d8fc64b6439d87dd0ede0cf44d246dd8c1a1b7223bcc7914d631d2121c4771a0e0cdc467860d048633a2467cdbb1b5e2ddc1b5897088ef11dc662860319de05bc2098b4f11263c1467148bb98e621a470948b998fa2e744348e2a906f317c6ea8b7d10d237223a9d38d2f2d11de01e86010ea611dc41b86dd82de104c29086dc906f18045c38b29066e0dac11c85e712d617e43ac87ffaa9e18a404b840d305111de5b88da91b6208e423b47538ea6148c9388851109a21543ae927f0efa1bfc766836b02e705cc5a147538c0239d465c463f88ea3ada2dfc68919bd05f619b836b02f916f634485bc8af7004c6ff43cf8cf61d4a189cb7d306a358214fcb79306a3572121c4130a4205bc31f417f88ea348a01fc6310b7d00f601f803d1939019e28f927a807b00fc12187ff0da600f4a7580670026334a033d4eb06ee53d418480bd02fe121c24285270a5a019a0bfd4450ca619141bb94f5017a11a475c91ef098100f63ff8243007e00f46708337119e5dfc66988bb0d0e342467f8ced1a0a19ac27b858d053e4cda01ec03f04861ffcbbf83cf066e3414003817f007a14b4bc3403d8c3200f40d481a12c2e191432984c123de119c8b785db01d500f630c846d295e11a47df803d23de53749b1880506c644620bfc7ff007e090c189977f1a0a001c1e783371172121c2428067017658ec1b1857b035e0912033c619106e02942aa80672c4605fc07d8e6e91731ffc01f88d28af7428c7bb8e55030a41b483943cf866e4eec9f594f50af6072429681a908d20f3c4a388b906c6445245cd82304625df22bdc31327d6234c47d845f2c7615ec45c8363223d23ee1b188fb1cd606d247dcd6b11df0a4488f48d39a0a001c29848cf914a334a2aac555020d22e6a2689168fff00fc3ff43ff87fe4252413d4e9088e47bc9ab480597623902018c469006206d23ffcd0d19da4bdc19b817d19c1131eacf951d0ca6131a31bc1bb2b3e4c8a26bc51f19c1120e2f2858d0ac111de344956e807f090c31b803f08ee0c24240977906260d4426b9451108621043ae87c30fd6120c64c44d78da6340c69a80070ffd120e64883510d1a23ea23bc03f0c3211dc1bb944529ea1a1c64b83510906326420a9577125d120e64b80bd0d56340c69f8d171a92178c4978495082220ecb4087d9046a5cd414496c902d6088c106970d037a00a40e3813a88ef00fc64d866706a232645da8c8b235a210c3ae92a3167100fe01f977909020c2426b834508ee199c2418bc512ca33a2241c0ab0da6001c8d688430eca120c5dd87ff80264c94b1b4483847e0da4b42403f89ae1b4c01f94eb0906004c66344d7868a1124189803f06ee5114a7a86870906337c72494431086200c66d841519b9120ea22868706ee53d41a2848309ae510c421883b10061f647658ce9082a339a26bc667195632b440291ac89070d14681892f10761f646578ecb19d50c4e30c86b509025de4241935713fe02ecb3a83a3075647bc021869529ea06a40d7853129a212ec48d8ea6807f0d1401f87ff09ae2ef433391ad10861d941b4860511960c4a3ffc8271a0500fe1a2803f288620ec3ec8ecb19d2233c4698265177d00fe5db823f06d200fc653447788ee340a31bc6371a0e18dc64f86370486338c2f187ff061233bc659816f092a4b0c9f247ff979623bc3ff4637917232641a2863719d1255e1b68bb491f72ed464784f7286222ac8f3957102260e8c2c28c95184a506c59c92a3191522e645c8c9111f625463009059192522e61a288b90d220dac74f48b9868a18dc66b48638d121a4469f462f8d22147c24a862e905f20bcbda8bd0905f1a4482c8b5e900b210c40184158bfe163420a856903fa0f0c43147ff868a08fc1b4803f1c6a255c13247cd83860704773403f868a12540b7803f062116de1e2853d092a4c0c2db8ed10fbe02ac11a88031d8e0a3236ec3370c7f2e4c5fe86dc8c6f05bc2dac5b506d600fc4179243061d16fe31e86370c7e16fc28c47b586a22092265c7811305090e4ad82430996327226dc3c504061ffc402927f0f6a1f3428d845709b605ac0558129037922a63ff927f3079132e2658d048c470cdcbc744cb89960ddca7a8ce11986188c67f82030ffe49fc7828cec8c4725bc71b80ad1c99132e6708623099630445f988a9015a3072265c3690995188ea7a83671792132e19b823f19da330c24a816f0995090e4ad8243192233741a2862306ee53d466f8cb70c06) (ReplayFast.packedGroup 6 0x4420bfc14d007a0dd4a7a817f053e25cc28186ed066205ac14885fd095e337435585e306ae199cbee83591086104c3f68ee50d3a1fd45ff823717110d5e6d8841306ad12be25785e30c2211e62f188e30586249c04d8b78853f1aac1ba94f50da60a7c23c8c011b5e340c70a8b8b08260d44a28853d0be2500a23ccbed06b2104c1ab835100263d4401d85850b2a163423a8e0d08f237621abc5e30d56300c70b8b8d06a224bc29e9402853f0dd4a7a83570da6178c14f86118cce5f74ac388430fda1a7465e429f97da178c1a88013125e0b0c6d1884317e2372c5bc875d0fda556cab5829f0b0a4d246e344af9a063c2465f4479a69235ba1acc35108f10d5e6818667197e20c4c1e417f82fe335a189c6671c0e1634b13417f86ea53d40bf850302ea0a4467480072272450c26884cf206a44bc09d807507bd05fe65c837529ea1b4c0bf8c0d1c5a340c5cb8013113e184429e82371bca210c3b5875d100635f4a06881f03c647e4713417f86ea0d4465c94f50da6180c0bf8ceb1ea216142ca858d1c4a4d240098de282ff180c1a8817f0cce46b47a888430b1a1d746bd8b952546302a0bfcc0f1afe2e641a8817e857f080c673414d829a34340a68ce1057e0534c2a8cc285831f7c3a6421d822612ba0a6c2bf0de600f418983570582053415297052e3e0cc46da8e1f02d6104c301892f107600ec3ec84730a2e11447e581a10a690536152970502d65c7c198814d307a1bf4422971f06620706497946f17450536496893116fa374404dc5f1092a51bc421883b108a211c3ae87ed0fb21ce437f87e12e6a17042dc886504b2556c314821d01360fd477381c1032e05341c74313857e1bcc1ab82c106260d646038b91046e17c4711889f1086129c1488ee486b30c4c28e983d0dfa21143ed86fb06b11f6e5d3835128a10c4e5be87fd17ea2df411b824f10861d743f6940d0626078c6ea8dd12dae5bcc2c2966d1b910d66611866706b11bee20986af0be20d6437d86330fbe4c0a3d9d1e31a310d5e15f87b319c60d5c62f8c8506a221da1abc81b1ba20d5c77c47b385820afa37dc3590c6247ca15fcced057e33ba22bc3c50f66200c22b86fb1b990afe65c82bf107647743ed480ba4e24fd470447e390861d74652983516811f6e9388cd68a330bc467542c186a220943178cb6857f0d440e1d46f125e2e5a088c2f10a3218e4320985b23ca0afc16083f7043a044438481c3071d1d4649794548dcf004c6d346df8b0a247a31fc4950a3a1f6c9fa44af89ee12ba2d6c0a701525464011806d1d85136630b8288815b56a4910806d2f1900f601e807d015a019c30c86f10dce1914c2680890de253ac14886190dce1914c268c8b2f822ce20e8c09f1f2105ce2ca875080cf02b464880ad193e00f403e80ad02e6136431f803d00fa02b40b984d90d2211240338d4727fa0742033c6910c0220bc428875d0b5a019c1a698352eba2f4c2e097028b5b0a44688851f2275019e3488b5900ce2d520b9c03d015a01f40b985ad0c7f18740448c930a3e18fc68a92b516b518fe649851f092a2544426927f2616322a2d6c691089218fc24a81d18a3e07445eb8d150dbe2d6a0e8c601105e2144426875d0eca1fb493f930b0b5a23d447b8d17179a2d449299795069a179c11b87b70c52085c17b81d12e551e160698ee68c7f35246a38b5917a660ccbda8d4510a24d743ae98351a21152ea3b91e4815b00f405686f10a9502b631f80ad19c50d4e11c975d0eae1f649068352815b18fcbcc807d007a1acc05685f9082e576cbb6951928ae5d3491583970ba65182056c03d00fa02b431f833719662d3c349c2391d063b2a31fc03d00fa1a4c31f4783b04a1d661ae926e8d2702b43ac8cdd06d60cdc349475982fa02b2349c16f2b5a213493f877d061d18fe01e807d015a112468186011cea2e344a48945066e0dac11c85e702c225ac3ac87b7296e0e1c1c5862901a2087c1fa831182a23b9a056cce90622129405684d98bf2105c24095db2eda54647329456892358142984311862233221f5d7172b2611c2188c17301590b7e29694ae82e71acc2fc935d2bb65db41d183b100865464a2b974d0ba63f42056c0ad19de0dacad68851109a21543ae877d0dfe05ca056cd7f1c7205845cc407d807a02b403e8c990de24eec64b800705be0c441f58c8d19221a4c1e2851d1d7a13dc64d43eb9a5a347469a83cf9152080a188d3bb192e348469c8d49271e34ba16fc6f10cfa259cacd865311a5090e29097a902db1bf442993f480fb02b464c8243015a00f403e8d2b1aae350c69b84911a9a147498187dd0f861fac45583a309ee1a348f395710b0a4d846a7407d815a090c03e816d1a3e34b469f85211a525ea20b6c4950a3e218c3009059109a49fc981860120b2213493f884f0fd61f2c3e184950a3e3474693866b09ee52ac40691e7101622aca0b84d907d60e4c2c6816d05bd01f6056803d04860c4469c8d210bf249c442787c30fd634bc6a484f700fa0f3c6a24311807a02b41218d211922180493888510e2a322c2078d2f1a92557c31f8d44848702b41218d251aa634f430686910a461b5c426927f2532351a121c03d015a323464984130c06090c1888d571a86147424a878316c2556c9ca88128f0716142ca93491a9d0c4630180ad0a42218c36b88510fda)) (q (ReplayFast.packedGroup 6 0x120c5c640b58c2a1adc0258089062602d42e58499161a125c1ab836d2b5e476c22b8425037e08bc257d5c920c5126605a85db06260a4417e86150d6e012c044854306621b1418c8321161a0d5c24c8bbf177a147c2d48e85038e14ac296812108ce48dc2b98d85178d126614882fd084a06fc3cb40b58626185435b804b011202d45868479092f2efc5de851f22fa0d241a68b2688f30d5c148836d2b5e115c889842488af0d241a68b331662095eb708b44816b0c4c30a86b70096022436286c7161a02d45df8bbd176e1d245e240b586ae0cc418985430d6e183c1b697b510a2213c38a87650fd6070421281bf064e013405580b508b6095c13485310a16143403c823d2b2612d425d832d2b2a147c5a28b8b300a2e32212d7b510aa1bfc1b6838a864f262c31b81ad0aa9095e35b86150a86177422d846304ae06a40d090030aea0cba12bc53128da08f6083831b26450706bda88550dfe0db41ac83868223519ca8c96b72dfe00c429b409b8bf21204aed976b23de5464a2b404b8c2a17e4240974d244e5464a7d400d807a003407b83752b0a53d4343831300962f246768d0919fe3414305853d0d5e16345a6834d084a070440a8cb11002120498288f0809700f400680f706ea58dc18994f50da6004c02581111786026c064cbc50cce1634b138b1a81370d4430c84491a06238c5928c03114e24bc04d884302d61d74ba8823501925d745f0411186a2044411e866728a2210c3ae87ed2f422d24c1a8b35195a025c120c481104d08f61a88d03125e210c3ae87ed2db6334467a8b4b26ba60d4657411186a233f4a2888430eba1fb467d96f3199a33c45a3983526ba32aa025cbbf06a2339c675804b10865142025c7ed2f4233a200ac00d007a0bf400a8c3900960d94189829117660d2487e404b98720bf412f836505224c0487e401581ee003401e95850caa0dd4a97816b2c6e1a1ca7a86d308920d44009836506260c9c0648b67002a012c9f2883b0fb22edc20887e11779012e14882fd06b243f200ac35104ae00546558caf28a2210c3f697a1195900561a885ef0822510c42188411076211c3d588030ede1fac3ec86ff12825cd428b87e10c6618f424b84990a4a1f9c088860b12c2090411e8015009601242b641118fc2044470b425786a20d643a888410fd6339c67586672f2e33a2064c48111e2038406440f7807a003407b86f306260a448a18d0d09ae33b20e0c09f0822223a0a6c53d0c16258207bc1c1007a0034224831301ee05343178bbc81ef0d5cbda93bf109a1be407b835108ae1e545cc41c18de6003401e8313179633bc6838ce306a20704421875d10760a448a18ee50d5611242f18605169e08dc12b88f32516144404d414d82fe053207bc62f01ed0c4e1b880bd24b20c4c17d40f799ba0db43078351125e00ec42188470fc61d943f686ff084603dcb6b838707160fd4465821f0f9905366068bfb2a7649540a644579c0e2e5c34893be829b1a4492f814c8627169411198651d490b0616083130de6338417e8c3922d6147c67643138582343216ad43728610b0637982d506a2003401e83130c5e30b401e800d062619cc6ac82fd19be0bc416043598a3230ba189c313185d0d5e34885be8627335c67486910ce60d442f18601115a5e7c42183670fda05fc12384ef24b2187442b862908e64ab448183652b310b56379835105fa0a1c160c3652295070e11b896082ff0db45df414d8d225ed45e2400d807a05341ba94f502fe070c00694eb0a061bb40b585fd0582382c6d98e211c3238745c78c050d5e3ba2160cd051a1233fc23c84951dc6330a006cce106ea53d41ac824f0da611e424a800d1b9e392c209851d078a18240098dfd05aa186c12392af08ae0b0216ac291225a07f681b8312801b0dd4a7a835908f2125434682a50da633fc2ff84af0c36091c27792af02d605dc1ab858d0bfe24ac5bd80132ab6369440a8813100249fc16a85692e6a07f41e18d5f050a202400644af8b1a0dd4a7a84790522330c28e83c5228253bc89644799c6236fc7198b9b0bfe163410191572ab50d6612786d31c6e38846818dd31c9a2e940098495000e14741e2834d109638046cc831322ee55042d1880523710c4e97083e0838705fc0a6803d06ea53d418981c319c2341424a92af02d6091c30d94f519fe17fc66183578826147422b87df0a350c4e0bf831319da338417e8c39173e45aa189c17f029a00f41ba94f5038633846848d050d1a12541ba94f50da62fb40098cc30826147426d84130d5e320c6fc93a10fca1fac159985b1c7a16149a48d9125660afe762930a838738dc7188dbf1c1631ec719868d0b1a080c9c6985a82ff053401e837529ea05fca2294eb09de4a949578687066205ac0bb835703860afc1898cdd28a220ec3ec88430fda200c2f18cb70826145c66d829f8c060a7a189cdb11a06385c4a58b8d125e180c421803b0fda11d4ab5955b1ae61b7c70842bf857e514441d87d9307a32fc24a945110761f643f085b90a2a60f442188030b22248446c809b16e90afe23c8d02838753d40e18e091c0a0c4c5c341c3a9ea33a419886d3000e070c33391ad1086200c15f8cb8838736f471780131bce180c19881c30076210c23a88031afe4b54aa08e2886af00f40a6817f06ca4a9214fc58d0e1d044663788d9127e) (q (ReplayFast.packedGroup 6 0xdd437896368223182c42d40e9a8ce029c082409b9bee12e2035c5e104e900c601e800d009600c419893910136566c92485c50b960444035811901d2340c23c821d27ea213c426876f24fe05cc6b88c711c1e4c2c1788641060d08766e28c5b03ca0bc48b4958d21c903a6074841330b210ac6b98d6d10d2311a074c2c50c021ab434884952f926174428884f1ab635746228715056502d624a8bae80d708740358d031c4e31dc178979b03ca02d41b8957f05fa4362035c2bf308e0b5404f84751ede3e1c16f80e90b4e01aa16acd7f189221a46bc42bf9b6e36f462a88691b7508765978b9916e62e1c5a28b9705e219dc2ca85231bdd044616a82bf064e087424a851d0222341c4258d9b10d2313a193c8371ba10afe5be8b91174e2d145d18b6d092a147415f875e85ab38e40c3c8b91c6905ce306985d1959046608c8b410c1a617459d411996ee2dc43a48b628223362c4258e42813700340259391007a0cc40188111013604640b981870c1a1484bd486fd10a60d5c36b4187830e36bc162cdb118a621a46d5418789261a4428f926110220b140898c5b18ba315c2ca87b682e704649c8970702e6104c3068521294a214442687150fda49fc0c38c6718c615ac63241878a2612549fe8ddd0bda375a0b9cda11b4631446ce82f10ee104669c88b45023205cc209860d0a425c0c5c58b8d25be2cb20b9cb7716f205cc5b84119a9462dbc5c18b2b0c1a14841788c7f0b2a2e0204dd391023233240c3809b05aa11dc63642d582260b1680982df227d09ae1789746830f33246db8dbd18aa36a40f294a305e2044ca55876d058904665978b9916e62dfc5c386790d1213dc17885232802202a088c00d0062012c9c88cef030e044408c821d9c3e22ec7114119843a60f43ee87c30fd604641358c8919021a3427b957084d7044ca188d0a843b37fc7018c6b10d237ca0c3cb7d0826520c5c88b85174e2cdc28e821c82330b5468141119baa317c6da87731b4d026e6818c771c0e1a2427b8df523c9012e01e800d0062044408c8187032606840d1804b048e4dd432686d10b8a0c9cad5404b852244ec14882fd0096026c1b690fe83270bf413581932d9657248318b11092258d20c9c2912dfe447a0c3c03d001a00c4088811902ee004cad78483038e14ac2969677034648840c3959903263a240318e98890700340888031007a046417e8b0d04d70dc49ba864d2d625bfc26b9062830f5ac4a7d934e823309ac08c81bf2b5e480c1b38b0d08ae0d5c212809b22f90466135829105fa2c341c282fd009643f4848818720c10446006803d0062044408c81c909060684190831b02d606fc362833105fa0d5c21284991272125c8b2913b06b26194111828d0bfa185c36b869b109a1c9493f848f0a29125e17e83310b1e11e40258601071e1e3c3f684970bce1edc34e86290b0a165425a96bb24b64bc467244b589b23ea42288cbc89330a4404d913a890714b40e381c9037e1b1c19886b70906519cb27802308360d5c09d843d08de0e8c1b380432c3e17f4a9f44838932163c3448425013613bc090848289333a1416f913a89070bf40258580823300f408c8371093212d4b548482896b00f40188111023212641b884b52c42135e16f8796896b386c964822f0096264a24cc37109de1264a8c81b32b5204ec2d291628933041c16f81ea892f2d0c59e8b410c7e2d2a23cc4790a42147c6d744799b76148c7034119807a0a4423c831b0232120eb1a94870f2d046601e831b0522046470d4479852200f40f591632a3256a44c540a7814e60fc054404b8096163a16fc2910b4a3ac20f5d09720ca06147b44111807a00c4006801305fa0a1c088831b06422c340f581c9038e14b4b3b81a124420b7ca749257064f0a34189c22330c90b7e2958193220a6194b5d96ad0462496c74442719e5210747b941eb807a0034018811106360bf40f58269ad521e5a0f5c28705fa07ac117cff92142063c7ba41eba44207062d28796832715ec46786e682231b1c58684ef06e2400c08881930392071c296813b2b1e11bcb94419386e25d7c1174111961a5c141b884ef050e0bf40098111038e14aca3381211d0a4a9c76941118b5a5cea04dcd950a3e14845f3404b940e14841ac4031807a0034018835b2e3e0a44152824f2d62610402597d128b650bcb0c9213035e21b40d188911ce252bc0f58193090e1214916827080970d6cb8f8291054a093cb5898412cfe3a7488f8e73035e0b7a018c00d007a070435b804b006258641898111052209a404d81a3240d026eb0c8111013609a613895b903250706198803d001a00c41938269037e0c4c1ab84250382474a134c03d001a0c4c14882690d6e012c2388111811218540884327807a0c9c006409b9bee1c4a025c04b01350c9e018831305220bf4143910a84d30c6c17e82e0845f06dcad48106816b2c846068bad181e21a46044031816a026c35b869b006208bca8c96b72dfe02a4c2094671df606d4036864d2a3908be0188313016a026c5868c1f08f22efc5de81c130ba2c741a6917c83832efc28f8bbc80630c4c05a809b03825464b5b96ff28ce00c429841c1961a307c0e08bbf177a61745db41c1983e0d5c198829105fa0db40e084252f6a06fc42883270eca02ac134822f0a3e16a418d832c845f0db45c58b651712) (ReplayFast.packedGroup 6 0x401c802d1d0a11ac2c041d9891e11ac7e4402d814200540d381a500721bccaae86c70d8a000408d81c9038e14ac296835d01464f04054802708360cbc211843d0cbe48c41fc84331e5e48f41de861703b25d2417e913b08d6457483791671f6e0fd41834001814200e4379852b002a067c275802d079a0f4c29681a1295e09dcbb693f107720f5c3628fcf00a6251c22481c9038e0d740ba8321063e05dc01780012d7601440f0400184260c0c17e913120623eb420e804700ca000212ec2f1178d07b6344868f19f900b605080390de61b1c362819f002a5fcc13b852b09d606840d1816b023607240e3852d099a0d740ba832102ee07b4016825d30ca08c4111807704260c0cbf18ad72f061a1c17e83ad1eea3bac81f91611f6e032c445425d814214b400a82fd00721bcc29584eb099a0a0c26c832b04ba3bbc175830305fa09c41ac82ab050d09c6775903f04e24584023888a875b0d6414387b3091d00b600a97f3052200b458641ed80a659341fc83971e5e48f41de83ad0b4207b2016c01509d6111c22c83f7127a00b4b4f857888b30bf489880ff223a120c0bf8eeb0557123c290913a84ef59dc050c2ab014209140c195a904ed02860508527002a0aac01c84592b5204ccae681b7036a13ac327869901ba0fec22f86f31e1a4cb4204848d0d8e111414087b088b3028429382ab0072041c071845888d712441ac44598806041c17e8eed06b20a1c290848f186602a2155c0a10072005429382ab08b256a4ae4922109d6126c46e845d8de61304ad796b109f5116605082ab1622418a155c0a10a4e005401c811b055656a4ae4922101f604ccae684eb093601d446e869925c21bcc2608f0d07b61b1c4c5845d2f8d0aae23b835d002a11ac4c996b9126e0c8408d80a10a4e00e41b286c705fa08bc1ac82870a42123c2428c33090e0aac22c84ea85570d9436386c52d7224dc18f81750236005409a84e50f2e5aec15580510d5111ae58880a083db07b4b364455a15a06147bd43f19f12061485d426d8bf25bfa050c039002a14c4282946d0a1202848318107132609b4963822f0de61b1408d835d05220c7c1ac8491017a1d6a136c0150a621414050946d1c3507d626f84dc81430054298850528da00e40fa96a90306453c99d86f30522046c05085f92a32106c13681b883eb0054298850528da458c17e8797035e3d640d6909708aa11ac0fa4317808e1cf43a087270e2e1c1a0fac0150a621414a3683f12b5e0c5c26696ff2c6a07d4b588ccb14de1cfc7e095a71fce011c568871107ea5382235c4770f2d0d5e1ab846a8923123c2908286891f281c660447786360d7222ac0390de50fc6c09904486af11342288fc483eb07d40fc806f004a028a0a4cf071d3605247e643278d423b5a181c357064e46f41f8919c84bb09742bb830287ef248c108435787e60d5a085c909121a042c0174133a55204ca1ead5ad19e90d5e1f683f523450caea64923f24ad0c9e1f783f723410c1e228809485df162c98042af86d6255a0ecc5710c3d020e08982be80731bc401c404b8522458a01cc0150106076434b95852cde1b4c01c804a83b31bc400a86970106561436983610692076401cc01501061a5cac283612c9200e495495a9035a060a056c58d0b2a304a041c0ad01061b4c0098c2a815b005424d80390d2e4aa4ad4850529ae0d5c29884c329ea0f5473781ad086e041a041c6f100721b4c05695a9010606b415782fd00260afc134c269045d0abe00a80ad010606b4a7a95a90a0a0d5a14bc3f30e11020e05695a90072020c1ba8ea6810700e400a86970372020c08340ad802a1a5c36992a9015a0dd41b0834903b3004c17e82bf228d04ce093812528da04ca056c039002a59bc34b81b7015a06ec98c80831c3504261f9850080731bc40848015007259240d386972b0a59bc14b4109802a00e4b2481a70d2e561408440398de207640d3837500720054b378697052f1b4c954804b80960bba0ecc6f103b1099619b82ae83b3005434b86ef0ba653d401c966f0da6076429582ef052e067c02583650655012e025801318d230fc45988b104ca319214bc0150d2e1bbc2e994f52cde5e0c27584ed052e537449e8661065e068407f42ef80262eaa14bc0150d2e53d4b37836100960c1a0ecc697255256a42958356807300e41ba81a702131bc417e80150d2e1b4c1b0834925520c9a01cc6f108ee0bf400a86970dde17342e985c529ea59bc35a86d30a5a14ac0e4848f033e56a40d29003065e0cac1ab82110c9a19849188331247a3b3c2ad8e470026042403b821307b6009c4c48e850072160406b8f7f03ae1e6c1f68045019e0bbc61c845525d9042614b81d901fe120c084448f8d2e14ac29686ef0ba21714a7a966f0da64aa4bc184eb09da537449e922b0cc254bc0d0913101fe004c241cbdf17ee11d45f244778de20bf400a869729ea59bc36990c906c214ac18395a906ae0c9e193914686af126c73484c2864f004c15f4307af06537488a42d583123ffa162c53f00790b060af9370806358bc21984c2802b00c400a803d0de20dd492386ed0c8a171436442bf85e233420c9c71b2c85012e19b8351188500c61608067009600c49038d670346064a159c189201509d61b68ba8843b35fc0be8d1682e717e440e411986ba5862006c03d001a)))) (q (q (ReplayFast.packedGroup 6 0x12d61b5897c890724bc50444438c02183450b416d890205b205ac51f01690d061a08692880f0ce42da43fd93fe246210cc52704310e86199877e873709944ca4393866a25aa19dd35b0735076e19081da863b23844b6431787d2236a10cc40704310b7e2fb893480af0fa402b41f98a3a3af203dc6751ca5010e02183a30baa171c2a185452b8a3c6403d81f925820b7c26b407b80f614ac78e41f9808601ec0fc8e61063a0c5c32b8e7700f65b347558df700860e8c2a08593031a3bdcb7882dd2b9655b46c4431d9e22195c73b807b00863a2c25584db062f109cbfc8f0a83f3195c73b807b097a12d20e2ca0b074a291203dc07b0f3a071429386571cee194432e84d90969071603d80430746449c2a185410c92168c2e386d10cba15147858f171e3207142138e612c7639e477d8451062e55b442481f930210c5e2a085431b86371c2c68dc480f7120c03d85271e3907162a185410742361caf68d8c80f7010c1d191270906150c2a28eb31e1601ec26e8f190a6a0c74c3383fd2ba20f6c26685051d2e112477d8145062e0714b1d844322020cea18bc14500860fb403d85410a861d0c18b87a11eca11f218ecf170baa173478184671e16113478c80430746449c27a85410a86201418e83a1072635941d28dc7283e370a1c9c505000e1bca18ec04307261504681831d0b12371226ed6c11dc1136e2a085431ac5136626b97e12511135e78b85430a82168c78c8f110ca219742748f03099e539a241cf1d0a8615042d18f190cae39dc241986d0de512d62a185410b46195c73b80431e223c6474584ab090512662c48894890715042a18d650905125e338971289230694a0544838a82150c6f641f98a82151c16e81f888ef288452183a51411045e255811688d700040e5435386820d4a22ec26d0da11166010805f0245115e2b9869a855f0abc5e544439d6620647554433a99243a4104441d86c603ac15297052289050ea318142883706147ae43f791f21312159cf89056642021e6c00107590f263449468875b3a4c545435985320b8219dd5b51d650caeb6c820c863f5724b8b431d87ce0f249db847c860f00040bd4303ab360c0a063c0c7307e0312181c67d27224e6a175c07512bd0b7e91583da857f241c19742ab9dea05dc017400185fa0002041c5f92ed900561ae86cc80030aac0008015099a0b7c0e382eb1bee0afc0b5819f03460684b3b983122d2020c224844a810711ac1438083075a1a2461b42bf85be005400082ab038e0bac6fb82bf0972593ca338027266217e4aed867b27250afe00a800105560b7c0e382eb1bee12e416f801500020aaca33878313620afa175d59b0cfa55749a38505024214bc74a939c85bf0b7c00080152fe25724b8b8b110a690b7e000810500020aac13a8470810745ac041901485ab48cc27442bf857e45a2155c36505550afe23591d285570bbc0009180854f0fcc15341938a4a064c3f4418ba02642240c59180854f051c4a742779a8e14846924275814e566c12e42718936399c26097f509d50976093812500da595a0ecc10b27d9052e8a3906f031a3dd20a4d4fb0886241419740a1855e1d1c5e5403982960522000c039002a028400095a91bee076424d852b0216117427541d9814207641b38039000256a400a8df70a5613ac09986990936042c260923d0d0e0cc40df835d05be49645868c1f2a7d076600095a9002a02846fb852b09d604cc34c849b0216130491e9849037a02f41488331000256a400a80a10a5613ac09986991bee126c08584c1247a61240de80bd0d0e14b425281bf00722c340ec918d230e41dc823918907e63cb20ecc2fd084a0974882419589d6014c485416d888e391ca8c974c82370ca47648ef48217191432584ec81df033c2289492812b3de416a90748003000405080390de656bc00a955d0a5614b417e80952b4e13ac0cf81a508d207648a38ff9031641ba04ac001014200e437995af002a5574295852d01de168c0858173012a27fc94983d705264e64275951308d1042e05082fd0002451c7fc818b032a41bcb3b8f7481df0bf4ad7801501de50ec0858173228e459c6b2944882170bf4ad7933f1dd60a1c1bf845681df0bf404a8173228e45747fc916522ce062cc38906f08a206847db409585fa3bac235900f0676471a016d011239212ac8d34001814214ac0168095000203bc00a84eb07a6014c1ae811b035202ec801810a82370d740de89b72e9503be04a802d00025464050852b0a5a06f422482fd06ba26dc898906520623eb403280cf2cb1025600a80a10a5a14ac00080390de61b14363955d005a025400a84cd038e0724aae84eb05fa40fc8ae906f22c203d41f992871dd648f4ad38f2f2e92441204ac039002a13341ac8287091e11ac0b991bf201e471c82997a901de0fcc0b687ce805b005405080390de61b14000811b0a5614b402781a5005a11a477d84e709ca02541ae82a7063a4c844864095809e028429681a5005a11a400a83cd128e084c22482fd000214ac04a915d20de3fe48b08fb7006a053c1f98045019e597a04ac0150142046c29681a5005a3bec01c86f30d8a11a427283d7034e00040e4852b012905ce15f8c2a812b00e414386f308920d7405482a702e6108c148821101fe097483b91871f7a46241f9809484bb097413a402d85fa) (ReplayFast.packedGroup 6 0xd6c22e843a807f2aa4378852b0a4e1acc282843503ba128401f85f90686098419684030976391c2ed80a7162e0ec47398e8f20cd029e28285270a561bc421a81dd094200fc2fc834304c2100c25d843d081a616468183b102fa39cc561403f89ea00fc28f832d0806154c25d80a71ce60b741a095eb15a608746fd8ace8683147cc2e86011d22421201fcad9162e135c2c4803f06822a7417882fd2e750d067398a7306822b2201fcad9082219f4a8c8469295e1b44198839d1ce60de4747803f15910e7633e839c89af19f419685530ab242148df86c71d1e135c74e839d08d10ec6282852b0de210d40ee84a10d1a125429384f50bf20d0c1308403097610f420683b1153a4e948f243b18d1a13d4c2c85790a962a620eec6f10a5619f428284e702f60774b54826d08ba5bfcb1a8e9d27c20d0ca4382610b51077628285270a561bc421a84e702d61254285850d09ea07741d885890a3e0d0c56c8b17153a5cd4346937d23c9077698b927902f61a8c74e835b2cfe17142fc912120c60d9c1dd80fb03ba098426b85fb15a62b54b708ace89cf00040338e9d06b609b421dd71f11dd10d6378867d0a0a10d421d845d09ce00041ad806689cf09b457c8af702f6433c7548e9d1f425bfc5338a95076e21a4579443b886a1bc4295850d0a0a128457c8af715f610ec56e82610dba100c2a98abd09761b1c273443baa321bc42828afb0a4e19f41a18469160a39cc1ce44358de214ac293850d0a0a10ec21a8107048a12ec363844709422be457b8afb160a139e33e8e7314ce2a54090886900525c2c57944a1800239cc033443b89ea264c1d884bb088e17ec6b98d71159635dc6fd80670d4635b221ac6f10a56141421a800100ce0d6cb3f837111dd10d6378850d0a0a2be40bd85890686299c565834d013e3de47b4835b258e2a541788f7487630cb49108992873b0224053861507390de674e808914e62b2456c85fd0b850d0e282848103be546421a40df81be566c24097ff135e0abc24097ff0a5e4db4286957b08690abe00680f681bf0d0c24085cf283a126c2828c33037e2c6c4d7816d0762037c07096772a3217a421d846900020de427385cd17ba325c157834d0f210de60de86f31d3a0de21d8c5cf0a0a30cc0ec816d0762128424084172eda020ca7494af08ce03640e5863b0de507660af81d88bd30dbc0e581d982b207622e7c5cf17920d0c9ae95db0de20e8c3198bd70bd22f72319c5f90902077c74e89af2a32000421a45e997a62f4428f8bd50daa2f622e7c6b909021bccbbc86b90de611bcaf882911506001c29889af01b2225c0e5815f2e9511be00689ae886b4d742408417002211b4a57922b0b9e174c3198e468757191c32c84c4815b02b4af68c190b2a306a1a1c435060a12041a186b303be566c33e96cb0de226bc000803d2a321414619949b08d20de40e482cd09ca11ba1a1cb1b06860eac5df4343868626e21d5c481075603842f440ad982e02b460a45e9886a0c142f4803d135d17a61d583050a0a30ccb3b8379055e0d8c2f489ae875710d41828481082e5db422394e9295e0ec41d584670c7626bc240803d0a0a1bcc297463b8c7606a42988505001a001c4da463ba9ea59241ee4435886a2a1c52c848103be566c04b86f115120e4c5414435886a2a2453f863b02de25da31dd35d0c762a0221ad35d09025de4af88447074610d45418343150a199c76088430e2a54dc540443596462d14592859510410d161a2816f20e910be21a842f0b411ab626984d122b51aa60038aae8d3708947cf46798cf22bda349ca51145a2884b988a388cf3147c57f41f9878a07e22c4d68b0b120986b4582610a3e2b7233bc24f2dc90ff6251820707f919ce1b58c928cc7027c5a5465fa4f25b64b90465da5ce56b232dc16f1575195e04596a28ca3163446a46498936535a2c4c26115bd0a069a0828104f907d642686f90b11010e02181f48583010c16044c78086131a320c04326e118fe0218e588c7b010c32d463780861ec2319c0431fa1187e021951c8c3b010c846427b808609ea308c0430ff5182e021902c84fb010c13e4609808622da2eec043119903ce02180f2878f010c1e345db80863bc20ffc04303fd175602188588ba3010c95844b7808612da2e6c0431131171e021961e88b7010c22d42d980860b62272c04309c916fe021943e8b73010ca8d45b58086547a2d6c04328c110c602184308b4f010c41c45a1808617722c9c0430cc5164617d95fb24b10a7e345829e8b1f1bf4422858986a25144a9d8d028af3340c9fa8ae0857f093c15282be8a332aa428c953b10764774be48aa68aef0db44d745758d12278a241d443090515ae2b589908ae71864a7a975123de176cab2456d954e147c55444d789ae2c4a2aac555147515ae4c2851f130d0aaeacc82aa8ad30d44ba941ddadb207721e7cd751abe0f3c6c8455ba9124dfa2aac51f145d151e30c9617123a06c423645458ea615022a1c5951555150634585148a6f32e4ab98ce68a4705ec2918d4d0fe641fa291cd8308ea370228cc62f15ed101e0b784068a2f276c25ec51f13b10e261b38371135e12f41c488508a2b17fcbe7451380262892281c0131445140690b8809204d137634c87b9124654ca26dc36b13a11366344869115f1135e56c847515c912f63078ebf24b9)) (q (ReplayFast.packedGroup 6 0xabebf682ae8a8f029c3698547191e004c99c800d13a1151e2b980a70bfa325c2ff85910d6a18ec47f89f7055e0d4434b92a90b7e00ec23985468c77325c319c5ff0ca117f605385910da61a549dd94450026274415797ed28762f3c69a85850c0a23522c8c0a7193915ce053800113a1105620a84839002205434e416d8bee5cba053c16d014e17f20b6c37529ea186441a935723de05b2053c483014e0004ac286530c8a18641ba963729ea20d4369852b0b21120e053848306ea0bf45304483814e00041ba96372b0a194c32a86450c3253d441a86d3254a5c141988483108e1bfc31981bf0a5615cc0098173071d18ce00097c51ee256a41c0c4c51439029eac286530c8a18641ba963729ea20d4369800d014e0e042c8ca1d0ae758dc29684c1098a15cc8f784e708d1029e30c8835001a029a1c0c3752c6e14c424385910522186441a800d2b0a194c32286d300261e5c1c089d7098a0b4c88a45fd93ca186441a82ae8bf7124c20887c48bdf2a6c00089ca8bd318042f382390db20cd41c988110ffd176e2138784821713ac085849b2fee4e722e7c6dd15c62b8434486012ade08e453145c389be18f22dcc21f0c4d16a61d6973a8b1708dc2014579a7b604f434b85b883ef18041b581f72ab513262f784c8827305640d3940b02720aa4172456b8c8a363a2acd5d3025d15561f995008aa7545ca49454b89a204ba291c2cd0b25147e00089ae82ff05fc67741018202067c9ed44e781f60684a2e44d789ae3ee48af844f22b5135e26b8fb3089a3ed226bc4511ec5132e356903c896b019c37891ff0a6614bc32994ed02be1214090802b060512ce1a683470b162732253c4d5099e413a162c2c50711128699c80070a65074611181d08287050c407445d8be24da4a958254887b013c993443b86d212cc4c141f782c207da21ac339047e1ea43188635094e132a201c5e703bf1d743f681de879f511434a966f073a0ec401e89d2876359bc952833116d60ec46cc8a0d1b0200341e743b18d82210c3f683b10d3a32aa1d8cca5141635fc161800d1ab90e862ff8eb4873b1bc4a754389894203da1a1c7a10e6507de30085e7066a08e41c993d110ca0e1c314838b04360fd40a881f68683364cace82292f5d09b633386892f3d098642386ff10861d7412a8e57070d087629d8595100d07762c68e4483a35324587417d8cf22c4a074c6032515019e033867d007e1b340be835b00021b24acd93470a16143407483eb0a52141c0e88edd09760eec93c871281d309b407441d180ce19f401f86cd02fa0d6c00086c92b36143428283eb0a0e072c06c94af228616240038ad282fb00fcacd97b100ce141401e817b0cfa00fc364959b0a1a05f40ee84710a52141c0e580d9295e08740e88ad2843b001c8a182610a45077601e81dd172e001c5ce417d80ce141401e803f02fa29a40eec17b211205bc52f417d80ce141401e803f2b3607445668acb02fa2ada05ac16f2111019e2828067014f001c4f040678cfa00fc36683312b364d1c28284f5073a019c053835b13c202d41ce81dd043a147c4f783b1134108764d189f102c2280a0eecdfb168a28140b089f2816b340c51789a91416291451d89f704722bb2053c4f5007e4d1cacd867d0d9a0cc4282839d00ce278c4f08601016a029c82c851f109e37ec3f591e5138d029e4d089c3014e28a205ac9a3138a28d4053c1e50e75019e52a8a51135a283c52385952ae20d0441985bb2b0500fe28286f1014e00fc05a816b0ad60e7427a80671ce626444f181dd109e1fac8f2897883bb4adc4c6406782d60e7427a8067131a077425a925f109e1fac10e89f723ca100c4de421d931e0ec44ba41dd8fe627ea05ac5050de200fc053856b016a05ec8424067947228fc51d806713e102d627a85050a4e1bc401f80a70a1607742fc83431d3a26342b5839d016a087451f40b58c02260436b884f0fd60e248f28a3b016a28ba1c4c9c5138602d620980b483bb15ac0ee8e730d4659fc93c96ff07760d9c2fd8a0f1412282c18a8a0483bb15ac4c3839d071229445168d0303ba27221cecebf13cd0e2610e86010dae213c3f58389082202d451791e5138508765198a55139e125410e91e526fa146a1c4c9bf23ca282a053c03f014e276a033c60107420dac4e283152b5a019c51a885113460cc43ae87ed0bce08e40efc86503c62232053c03f13c200fc4f1839d0a0a00fc1c48ebf03be13d41d880a7080739cc4e843b18bce18041b586d9066a08e40b085610f122044a5a859d070e0e2c314841305ee1d121cec03f132d0e2601f83798de2279a1a0d5712df620ca0efc03f0de2149c28289db03be0d044f3421d881a104410e8a0f148e17e41bc843c868313d44f08ebf02d60d0451789a10bce0e741d88a0102c227bc351967f145216541c443b1934218042fc96cb1d3a0cc44f7836b2966293a1cec40d082228042fc92ab087a28a41bcc3a310d50d060b58b1e83bf13d428285270de200fc0b589db0a56077c4f3421d881a10449558a0e83bf3afc10e89cb1a06155451786010dae02d462c884f0822104c4fb87cb1416286495d96cb03be04a44cc421d814e272451681dd9bd24792053c517256e213c3f591e51375019e4d196cb2b5e280c51a8161062a27c41b3967e807f1bc4295867d0a0a00fc00080670942) (q (ReplayFast.packedGroup 6 0x473c82b84d123ad18ee0538a9e8c6b4c3455c4573acde126c2828697275e15ca318c00115551896033946c826756a4099458780ce4a7a03fc58700fd188e68984a9189517f663283331a6516e62c58ca30b72275c0008aef02e60bf400086f1309a19142fe92632e0117f6664817b0cb641c22f9d44512f516e62c585b9194517462e986e5246916e6c1286f119a9169e0008a9310d22b9a2c5cca30a9a2cfc2fc85e9191d15362fc8e9d13ae000455245418662162a241c6010bf90cce344836b06660a7417895630f120e1a101c5e30906080a253c5ff06723ad2244c50513ad02de1eb80b6875f174c2e580dd0b4d0aae1d7802e803f007c15542bf803e0afa22cc01f0d050fde00f83f68237007c08d4149803e0522225c01f128d10f600f8e8c8303007c0c0443b803e5f620edc01f03b50ed600f8ef48763007c73f4395803e2322149c01f05250c3e00f87f685bf007c16f4279803e0ed210cc01f1251064600f891e82df007c24440a5803e246a03cc01f122d018e00f891280c3007c487405f803e4afa02ec01f1211014e00f88fc805f007c017404f803e01e2026cab1009a2acc0298aa500ba001c55384f70de2229425091cd155a04f42c6905123ce1354027883280bb014c21d8aa480a7013455986f1009a2acc99c959b000e2a9c9a393bb23fe128437a85a30ad604f41ca84fb094e46d2026c6b912f62acc0268aad0c662ac2026cab115664eec2f186670d76211c37f88430fda61b4552804d14ee53d41b383512a965fb41c58473000e06fc298404da9ea2acc1b9804d153d013e4018540809b53d41b385e3060a3cfc55493e502de20ec3ec920d061d008602686f10042029c3698013009e330c2ff80012cde00f40cc816b2e3e0cc405385e300a636c46de849527ca09e441d85850b0e1f646e3973507624d246d140538b1a199cb138b3c809f029c65e4021809a1bc40538bed014e008466183511d6a3302026d4f506ee0dd430986950de2029c6468bb912c6330a010c46f1979007e010804d00a6007c23488c48043007c029804d06ad007e00f804f0c46086400f85290879007e02f805d00c2072c0308021003e05e43184061809e064443080012cfe00f2027c54d110e174402f806100ba018c2f988890c02007c026804f10f6554c43a8481014a21ccc2e88790b72188c22c844a8be7153444385d108e64fac43e85ff0bc6218444283510b1a55d4b09454d8322218402f805d00a6013c03080632d72563c294852d09d617cc07b854d29e51746440819100a6013cb5c85290a5a13ac2e88942832318d498b863b0c6a218402f805d00c2018c000824f0be6189418d8647091a5ac407b85b90c4611640c84647803e218402e8053009a515c0528e710002093c02f80210da2418c07b85b9024518ee31a805f00ba501231ac86100be0174029804f0c6214a429684eb058a072a318c04d009e06d443840f381e60b9203ec37500f9189602f805d0042007c026804f00c2018c0bc90430be5188e293843c8a1f204496942198a660174033850f0d9239c410c46158672199c27f454d86e61532287c05f00c6143a2fdc5eb0bf51746029804f1c7515362a68e7b0ba1143e9da850e8bfb1b6440887b6889f113c89645b98a0a10f22c8c60d061915cea7693ed098613a434084fa86af0d5c7e445638de24eea05bd43b08164a4c11386990c2a1c34bf693570a1250e473f893300f2119c23494a10b9202dc43f94c90c96158a227cfaf089e44ca2a3d0312276134489b4415882a325a237c46f073a029a2a2c6f12e0111beb8086f1014d10eec369338881b00044f042af8bf2551a0a6cc4105da21ba053c14d014e59bc00689e0814f053468280a7029a32640a682af06d208fc6748d030cce1c144f042af978a05362a2843b0c32151c0a6840d055e0ce42f180df0ae611bc34b850509364aa4bf694d7034e14c427d8473273a19948d688430fda1642237c619081a11ba2c8c0ad0c4a17fc5e14573ac9211ba2a2c14d0bc60ddc2a2443b8c32151c0a6840d0ae60ddc21d45738c32151c0a6840d0da615cc99c846e8ae7004c5dd42af829a151c19c85e30c321034157836729ea15145e383a117851516b24800d2c2e1a1ca7a89e3082a277a21dc6d32c6e004cb0b8687029a178c5f58573082a2eea157c547029a0ce4369843b108e1bfc1c581bf055e004c25042af8a8e053419c843b108e1bfc1c581bf070e210c3f68619081a178c2a2869d0ae61a042c88bc3055e26ba2c8d6fd2cde02f47af8653000e567c262457397761d8c66645458c3210342f185450c4e18a42dc83f501aa054447188e7178e59bc006965c8a8b17fc5e3876319f910ee2f19524881b0ce42f186b10c0a08fc1b485450d7a18c431a843b130602ac3c087ed0fea552c206926c8a8b08fc30286b1108620ec3b287ed241a5a14aa588e9015611ccbb842a1867225341c3863505421e2a0a6c14d001a27920a6c5470c3259bc45785fd029a0ac414e833319a630e42c8849b129a535c61083c30cda15120a6c619029a22bc2fe96490ae6334cbf6849b29ae0f0c27d84c10cca093c6438c390a8a320a2fec50519a5053630c883d0da605340098590829b151cb378bc9047e186467688af19a627949ae862319621e042f2814c8b2333fcbf68cd28ae71864ba681a91865) (ReplayFast.packedGroup 6 0x3e0408380d909720b1c29582b30252577c39687310f3e1f5c00881a9087f13ac193c001007a0e24b3f800d0839004615981891f02134c09483e9029e041cb1e852d09fa3a1427580d7094a12ac22696471efe2b741c880110771015608380d91e9a3f6419381cb034a406402a845705650c9e039805fae265d2a02ac10d012e041c06c80011d0a13440e3810d012e0ac4af987290e42543c7bf872f0ef2011c0a78189006a015421f858080ab419402f9087043e0154193447581b20694b1c44578a5612e221fd5e320c9103e268908482e300040b8835c878b521c0e5439f922a10fa17fc66f132d0aa615482e285bf1a5c9544231abde56a425f82cd09ca567a09fc1ab027d017e118805e853319c414c423f8caa0b34320421d86ea25ea03fc9d500fe08744f289e7250a11d210ec97b08ae275403f821d047e26bc4f2853d2566204c20786031182208c4d4423f88ae275403f821d0bca186ca22966f06ee1a1c4ec83c505be08fc52942df8bca163428a91572e1d08fe30186ab040628ec28e85b6843b087411f8a4b149a199c4bd8a37261a1884b758a2a847f1a5430984f112f5087610e823f135e0b7c4ef423f8c0608fc5258615149908fe34a861329ea0d9c11f86b1081e180c2f292b31146204c3c082ff041623a210ec9f913ee0e7c3338953135d01fe4ea8457095a12cc03f86f12426277439a86f12c32073c10e89ec80ff12cc25689d5081e115c37892132c322914511867500fe158c52544b3897a12ca26cc341135112f625689d5084a0de4909961909790876358840f0c06179439a821d0472267a25eca470e6a289a259c42514a912b64f189d508ae12cc21284ac896b4e445a244ad881e180c2f283792722265c3588239095912ce2128379096627ec328970089670de49c8835b132e5c0425992b9148d12ce43489ba895b08744ee447593460d0451f445788ea2752212c9970683278c12ac5e70d120954241856106da10944d74255895a16544ee84570b0a1a242f3860124b6078c1a084db24ba21443ae8255047227421a0c4570b1a16542c28689095a27744ef86a324b64d84155959d0cba20a41b3897b135e0d04bf196bc895b0cc422b85952b5e277222bc4570416136c13689e488af1b4c379913f095a115c259836525920aac8a544ad86ce27941a7826c88af1b4c3799701048e16342c285e70c021e64b7b833113ca277cac4889f12f6210c27781770fda276c26e84bc884b26cc4f289d10bce1a242b0836725c6179c3448867102a1facc2d89ba87770fcc2688558803f397c00f42df8d2a17ca160c001162503a6357841301d1096e4f38001156908062ca8f508367279c00081b315b22bbc000825b14e5076e10087550abd076605b95728367273c0008a9c81cf124c1d284b1029e12b2038c0671ce612940d9867d0d665d8c0ec963d00e25b2c2fc8ebb309a04f416084c303b62ac41d183b70b5a00440ec858901ce1362160c4a5036639ccbb181d900e219f4c26806702be0dbc0e582df01062ac466585891b09039e14382f1155e1b546184071894a06ccb1e8e7303b219f403386b301ce0b040af81210caa194c2b581cb005600a4b3e806f06060eec0f983310d8e1bc492d91ed00e22ac42b791750b42091c2128ab481cf519c25281b31ce65d8c4bd83ad0b0101c673984b5094a06cc0ec80670cfa1acc160815f024215ac0e5802b005201c403780e701b207cc1dd846908ae496a0ecc67d00ce126caae939d03b256a41b781210216072c27597e70052020c03780e701b213eca57972489b316248b24425837e13642128a7f1506296453a8a7d0c02179c434866d05e2617454095612a9229e221ec1bd036e036406142ab93c60bc44dd41b383660aac7398000855710f41559202887b0dd44f342ab85560e741ad800113cd0aae148835b00020de489f41b3839e162c73985a709de0dc421e97050caa400c30080010cfa1acc03385870982278cad482c107465c740d989dd01720aaa2d3ce73000226bc4cb89bb2f36278a2c5ce730819073e0e78cce8ae7073c574454d839e15cc51041cf8a9a38fc4eb8001039e2b9c2c584230b71162e2fa867b0002153432f92af0522169a2a7ca2700022bba2a6c54f13ae0bf40b9854d000216942838127045e5aa4776454d8a9e073c2c589d70bea19ec2a685a78002197cc2381eb1bee5d2a2c5cdf1168a169c50f454f839e33243518b451be6162c20898591bae37c434485e72cfe0d9cad6856110a216146b287ed28764acc6ce41cf839e153c5c28609049e0d6cb58866a8bc316542f0876103c60b8c17683870f1e1fb461d96fa8cd735a45c28a270c770b3c1a695508c1331ac4348e028a9f1bc42a2d2b90a89079e20b8608839f18042f08cc919a21a2433485952e3a55844338815102620443f287eb23ba153cab897c907de055427e87d50e9618d410d86010bc2152429d86af0b160bc420882ff039e079c2d389c08c6b0d6c1528e5a8ae7000457444218cd619b43348c62873f108c1cf85730c6a10844fb803d158918d62118651073e15cc3788d551a821944378842113f2133401e8ac688431944378863b073e108c2b984210cce18d44f5930d13e118d62108667007a18d455f442193de00f455e439f8ca21b4c0098c8e87330e64210839f09811946a758a9e8c8f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40b184a5017e4204020821720be09cc8324041807e41f4279831720f500fe0a2804707e6103c3844017802203b401b8f4d20b60344a058033210a00fc8448037002251b425d940b2032416c0a28047002e41e47a680330a0a149c83e844707da109c2ed8acd0a3a2b2a00bc011006e51b425d907902c63d34109801720fa111c2138ad5151e142c179804f290e5cea01fd0852032416c0a2804721021344020872d0e6214c43eb878701ba13cc060907b09d6112424083e9117a2a5456580570a4a2bdc95e858d0d160bcc33686070bca558201bc01100aa0914b7c80552e7600fc01b804300b20ab40f5405980aa5cec0088aeb006e010ca0585c90b8a091402c80b90a62170c233405980220154b9d80370086502c08481470142177c12280590a6a1b1c379405980220154a0580a10892042407a803f06ce11cc22f848100be0cb426a8ca515f62bc40968af70a221cb43cf805908521e948ee95ad15f102862248055021203d45758245007e004436980a1065a117c02f84d5290204b202fd0b3030a3e02021c05f008602ee00683888087172402f80550022091400082cd049e171457580bb0a62010c23340bb80aa00fc0d8805f0173117c96b847080bf0154008824500020b74095803f036202e4084403780aa5cec122803f002200dc02f800103620b74084812b017303d40a380f9099a04b43978755017202ea07cc07d071102ee14881ea8173097c13f8f550285017e01b805515d6091401f80110502017c050c5310a6a1b8c31e405f807e015401b973b0022502c084814701ea09141968589099a04b41be83ad0e5e097c13f82dd0eaa050c7aa812a806f00fc02a8aeb2e7600dc0508245002202e431e805f0a6a0eb41bd8e730de5017e3718534806f0154122803f002200040d882dd021204ac0a3821b08de0154008824500020b740958037007e06c408480f5008e0b34127976d15d60e24266812d0e5a1c9c05d8eaf0a62058c0218505024600acbbb8a1b257a540402f40bb88b60c64a5340b98a620286230827d075e116a042c1630751015601f801101b2057cbce40499d222bfa01fc05508ea004402480552b520b4c05c803e80ab012401f80a10022015422a80bb07e203e4b9d808507063d5a07cc225292902ee01f8049002202ec1698225263902ee050803f0092015405cc7f10f2d0216008803f0092028402a973b010a042407a88c30e4e051c02385551d5e037414780a1007e012402a8796810b086c3b4812a80cb0fcc3968727257a155402fc0d51ead015600880d902be14ac0e58001049e0b3400c80550c9e1964276405582be03640e5852b09d6035c2c9869900aa02f42328463304e168436380ea80ab057c06b85930d3213ac1389507005600a4b9c83da8093004412280d902be11ac024803f017209cc0e840498022091406c803f044a03f490e82db00020b5ca46403f814200440c4824f007e03640af80492812124402a806505ae4874296852b007a017c26684eb2a8a39b4a7c84a52a0e5a3caf1948900560ef41af40658022062401f84910092502406c80a10a56019404240b99ed2063488a408582be13ac01e81ca80cb012402f814b0312004401f815f01b20ac403293c7010a087c35084751e820152032c049002200fc0af80d90312093c17182a92a861984a83849125c2130405283f9039602ec27683d88093004401f815f01b2062415880a10a560b741698475039614b400c84cd09d60124877902f21f243147ae90f7008e03d40a38131043603e2024c0490172435c7ba903f22c2457410a80f500ca04c407cc7270aa902e60248217017203e48158f45209a412c01b81cd02aa0fcc06981db052e0db400940f9842e01241e180f5028e581c098872f0e4e1d543a581110d4203e47b483ff1f1d04468708f55116a0444b0540f98d42155489883ff238102e67bd90472312461c01980d301ea0a9a01fc2950022062412282d32e762bac05082b302120bd4af780f9059a0b74127803f01b6055c379801901ae177201fc6c7052209ec05e80b904de0784029803f07310ace09481b6852b00440c4824505a65cec16e812b0436050c158940b021203d414a88c32c0e0e0c39787550e9622d4b0582050aca15242d190be8313062417e80010b5106260c48010814302848c8429580223dec0c297672159028600884711f2206348c0818905620b7416990e5092241548b4821b02be036407a88c32c0e44fc39787550e96072c00c983101423bf487d889d040a097c14a91d48313057c06c846a8287106c847412ba11606147ad41099e8a061481240a1834a00a480195070142141405e810a81af194c24d82d880bf3e240c6917a80ab3d140c690448033000419394090079004608380112cd6017a008c10708ea036425c805500223cf40c680950a5606a421f810708ea036425c805500223cf429582b312763f4c07a812b0e621f5c39687a11d0a13443938047038e14b406b80d307760fcca80810904263cbc46f9005005a109c2cf847e802312e4083847500aa062429582b31e8a004416380011d0a0ac42688143094a12ac7bf83f92c9a0e5cad385f7049e14b422580192c1207c405282e6858f01540c4810708ea3d1400880d9097214ac159814f2c7a14b474280d7077612942558f7f073e5932008c0550312) (ReplayFast.packedGroup 6 0x4be369812f13c107ae2ca892482cb05940df868905da0bf49f495e3054a59ac11281eb066229944d7970506e2544414141eba7d259ac17e86d303ae06fc34482ed2e3e26bcbda838d10a9075e4cb81d703b70d044f041d785fa0d9c0e881b3135a5bdc0df82ed14aa0cc41ad8a570cce4ecc950838e83a3136c4f341b38aee279a097c9e713c6217c4ee4083825e06cc000808306ba56bcb658968810706b4000812f0366020c04b95db0746074417885f90d12079c0eb8a832f2a29b20ebc12f0bf206cc0f38001035a020c04b95db074607441a482f1052219741b680df04ba29ec7f841d18bf200043448a990c02296c1c98a8d2e3a079c54b970114ea56bcbda854110a106ce09781ad000206cc17881d0836706b4000812f036607465488a991d0e14849fa86dd10a221345468a5b0fda49fcaad97a903a106ce0d680010cda173c0d9860d0a424fd463f884d24fe5ea454f81d18b0a15cc9a481cd8a862aba0d9c001154504be00086d30de60d9409741b1867a5cf20d6c001156106a60008ac1152e2c242de8ae6831b15a44bd4189893617720c2ce631375060e00089ba82970eb488241438002050c283814a82af11241ed835682970f34882414585de451a0a1c001078904c6037869a825f25ec1779180825b130c24e95c0825729045248d0282530d5c55141278c463622092c1b31b150256a33963d06ca0bbc04a933f24f20ee208bd777077210042974111837225ea084c2c9096d03f61a08a4281cf042c51f80e7055e28f206dd59d01b5039e51c8a3b1346039c33381092b02080407e40e79472042c51f860301cd042e51c834113450426198834f2d9628f207ec585269228d2073c0e7142903e61a08a1681eb1a4424a926110761b042d785b32e0503b60d6803e81cf11bc4bd40db8b065b742be40c181b611c406d80af0181036e2fc86cf015e0c6c06d96a92c6a521c17040db815e0c7a06bc0af00021534664865b30bd026e21180af013606fc06b809b037e5c5c04d81bf01b611c205dc67d015e1acc32080bb080215aa06dc0af244201b4039921f0846026c0df80db00024f841ac40db815e586406d84af0489036e05796ff04ea060a06bd6ff018309d4082409b8182025c86080d7015e026c057961900e20d7206bd0c10182036c0578001013e108c06b93912c7a0f045a293670a99036e057830681af02bcc2480012722031eb1e80671d110306211897f218102ee0578121024e00ac24f8302815f602c1ad80af01822b0c057824f0d92602c1ad80c116b602ecc128d15013e171401e883d1aa6474c7c8808904ed030605780bb304a03040638cad013e5ef405a40c7815e2d22060cce9015f02bc05d980b06b6609406040afb0160d6c05d80c7007a093c36485c5107a02bc5a798252f6502be063939101ae036c1b58161168a0c54057952281b7035cc05835b017600f406398252722324c8e985212f662d145a98595306647545da82930b45035ec05835b0176031cc1280d72f662d7206bc0c702c22d2a063d80b06b660949c880c7196632bc645836b2dc232a2063d701304a02ecc05835b073a03060bd913f0b4a453c2838470817760944e989e12e02602c25680c126a6001c05d40c193c202f621289e6817727841279701272212841ce9353277601644ec85a31482191a05cca0b1412266c12a8a0e814304a4265407d847a418a03cc00503ad019632580d680bf193411f405b8cea039a006c00d00f90136237804c80b31ad42bc4057829e045a02ac5d9075d011e2108c2680630eac018404380461752020d013057245a201bc30f00f214ba00cc3b7255617dcaca816e80234bdc6864005aa32004401b8f4d000a000400c905b048a034416e82d320ba41bc0a880411dfe40640219065099a086c158812f0e5e1cb43aa87790e96534c17c83e3008e417c102960b210e1524b4d404781b6608a021c0bb01f1010601b801920b600440028001048a0b4c837838320ed00660028011006e06a406c8001003241941488491035241dc0af84cd2032097c05e827320be00fca8380ed0262578c397906f0eaa0dfc44e907505ba417201fc5050215005e2908672800b0044bb38005006e419406d8273017e009477e4005806e0044122801705a641bc16e905d05623d3482d80d11d5a502c80c8145008e00cc82f81cd000a42040b1863d007e1124020907d08be41ecb08908700f207aa020c04107ce0fb483d907909be0212020c21b01a200cc02d872b0f7e027c23d403f839a406410d905b028a011c020907d007e0f9c1f6907b20f2137c9d440418a4e4222002d01920be086c7a6905b01a205140238033000a010483e80dd2682097c44e874f0eea1bdc17c83e309f203049a08027011e023402a4041839a086c1f9803f83b6097c8fe9064800b3d3482d80d12032051402380330892001483d845f20fa4214032854a802f00dc7a6905b01a20914008940b203200cc00b80270046023c046937702420494837807502c612948408041008600fca059019028a011c063805520fa0a5c18b84cd07b241ea02ac0471d5a0c5c83d966307b61334bf185710e1216841f794ff20f1010e00b80251dfa07aa01fc449007e001483e845f20f5010610b821b20be1da482e4017806e3d3482d80d10022502c80c8033002e4ddc090812520de)) (q (ReplayFast.packedGroup 6 0x567ca97864d0caa198430f815d0701018e03c8009000200ec01494f50d2e20d42e9832f0cc2018c298840909d1018e3698062807700a403c80090da6022c01d96492d464dcc298800100c7004c244403b80721bc403c808b001200ec05396a300c614c201dc08b017e57c4036803a80f35b44957813f0052091c30d94f5254a0cc4a1492af01165b4401c80090de261b403c853108e6086c06e8085011e37646ed8ddf1bba31842ff81dc811f028481e9041099e40ea042c6b529da15ac07d842f12aa029c0bc4079ada2018e003804b881a2aba01dc97b244208ba01cc2fd001300a401d800929ea00e4025806300c1012e148897b0096447c1698e1a809751ecb1a4039801200a4a7a803900760a9417182e7064203eca2e8ea92db2012c882861b2e360a32034ce5d05cd018ea78947b270e091c30d82852db204c41064061848e186ca78828880970a444bd8e1b2c42441201cc02900760024005803906420244a5e80fb030251ecb1a916c807348d41688418801700a4123861b2afe07bc0f894f50c36409c1068808801300a4a7a804b048e186c280804b254a5b4430d82470de200a4a7a803b014e0a9400585311ee240dc7af80b30012440487194e30d3d0026a8c8f71094a142c286804f0426002434f84971ed60a12004d621010a45748508f7522a2456406a800907c9002e02594292da2186c123803b02ee1bc401494f502ea029c15286b50a4e2c4400582e72b3e3d7c05980390ad610bc4aa4039807600a4016c1c12985002e29392a52da2186c12386b528f65224b8c82d30ab61234bea8039084606442178a111c3604ac01690bf1fe6002c7c7404b807605dc3788029054a093c148804b0376018441a81890bba5f6c09a85d12bde0174126869f06020782030c029009606ec01d81770de253d40ba80a71ee214c4588806103aa0a4409d959f00ea01cc0ad981d0b5608bc0c8801d935e04ac00e40618052012c0dd803b02ea0a94378813b2b3e056c34f82e880971bc4053803b02ee030ca3d841880770a9401486f128965024148803b014e06e420e947b220900ee0149409054a512c148897b2e86458a018c2a51ca100a61ba802900621bc437286e312f60dcc191831b064a0a440c6804b007651ecb1a911e80770a444bd86b501e614c401d911e80970bf41d69146807710c46b54031805200c4298821d06ea0dcc3788a7708e62abc302804b162a0d4401d404b8c0a2acc333835109fd00c610e802906e61b8c35a8031078e012a018c375043d00a61b983752e6e00a4b3593e9029500a61b983752cd64fa437186e50d6a093c15280290b6a226c173831b17c60184b279467004a4fe42e34029805214ac29683752c7a1b8c2e6849d054a1ad42df83d900c6093c02c83731dbe1b94369829100620d5c0474031a8ce0dbc018402986ea59acb1e852b0a5a0dcc37186d3089200a412782a50b9a0164034849d0522038403c808f9ed23eb489d8547032501e635a85bf27d2036405f9689011e0b9c21984c32aca155ca67406986ea093c152966b27d20dcc35a85b511360b9c18d8be301c20186ba5897a80530dd4b3593e90052050c28382ab220900a6030837306ea00a4b3593e90a561b94378944d00d25d341b28079028a02540b9407986ca26ac88a406986e651340368375005259ac9f486f1015657c49c3807913560d9415590fc80c30dcc1ba80292cd658f4295852d0dca1bc4953806100da01a405f9387011a0332034c4c32e9a11b4220841f04f21a041fb806906ca5422030c37306ea00a429584c32c7a14b437186e50de2072c06c974d08d252bc2368441072e107c34093ef0c3a0d940304029acd658f429686e30dca1ad4099815f1bee190409081cb0d0200a406c8ccb04125df47b642258b5225ea10fc5050d5102ee312852f0a66057c05d8df684370feca634219849e148a10bd67f034639ca049c293082901ae2ca86010cda0794049806a80ff280c03f8a38842b33cc55589dd19ca00041278217046620ec3ec856719ee085467c846f197660f466c966f178210d464a837529ea33d43198cf0842f085467c984d042d085610f8aab13ba235c10a821b0eae1e24408883b046608641b38b4507aa0d34112884d070e0e2c239877d05da06fc0fb8531192a019c28482a506b639cca6182e48433086c41d881113ba08543008233168a07ecaad858519ea1a7467886992876086465d8c950dba3392119ccf70ace4f92112c6010436143a10fc63113b9085e10b8ce4842b000412786d3007a03dc1ad96b1042a32a210dcce523ba2aac1ea836b192a0db45e087d9043e32ec20994a50a4218e428d816b0332086a10fd1dd2f92336455583d506d632541b68bc1048e0d9c3de829319e2471420b821713b9086e00089dc842f32a42088cf519e6085c67c86012e063364555821519ee1ed44d98cbb0b0a1634a1d8cf0842f32a4679804d197610ac5a24215884633944ee8001168a027c1a9834d192a0d6c47642058d46147a100c3d7016e565c23484eb2a2614c20e1c2e3046619da017c24b005d04be369967f06b611cc74e85df049e5ac405c897b06ce5c7c4d7812f0aea42e2097c7ed135e183c3148a43134e28e429d81c281530bf4127933d24260bb4a78947b015208041b3812e8403093c36597010b961714909957f05fd) (q (ReplayFast.packedGroup 6 0x2f1c10a83772cde5114a7a8cdf0ad633f428e83b70f5e0f3a00fc0290bc600b4053801f167a2d0c21a96831636080c1bb94f5168d007e01483390cce46b441d85e30472129c01d8039014e007c1bb966f29ea00f44ef403b8bc60ce433391ad10861d7411c82591076483435883690c0a0a8457e8a3111d229c4133401fa41a2ee45e180e9003e53d201ccce70c261a544b19445177d00b619c8667235a210c3f685e314ba08e422e81e3009a2a8c9599793154247e40e640299566002c0538b4d04720cd42f389e5000200f412786972cde19240c4939d17920a6c91e83691daa6062011c02100121bc4011802913ea007601e8505003900a600589d1003b029c35a8001007a093c34b849b05be19242ee93ed273a48f497083d1014a042410c94f50c2604e40768245003a14c2011c009153d008611586d30026334401086d3002600243788c8f199e33342538cd280431b4c0098009191e1b4c37880130c261a54a7a837719a6333c4b18bba803f0d9c474401da9aa171a005c505000d002600480290de2007c00580a7007205d40bb8021003a008cb37931905e9008e00586f1014e008401494f5003e008c29884f5000e340c8818cfb19d207e466e402380520024005803900621bc40bb80a7003e05d401082a5003a410c32b824701ba186c2939429010a0bb401682990161007601894f5014e0bb40d580232c7e3dc4acf807500e601b42d2853107be16ac0cd848d01461f4c0c8801d13262b6c22985d6804759bc01140398de200a4005801f001200c40db92af014e06e4af082a528120a441978021007610742e585d3020e03740a493dd13b201fc28e8fc2801700a4004801f00160bb41d682a528962982005c009075a00a400f800905da00e402a808b00b2002caf8897b02f203ec70d400b854a0024176800b00d1016604582a51cba125a02ac61929ea29841238054807300a4a7a803926e64b3c9ac82470c360a14037832a807300a4a7a8039048e186c02ac28d00c25b64b8d4039803e00a4004802385da298200fc029003e040401193db011a04f2011c029003e04040ac94f50a5a1bc405381a500421e642e993dd027600ac1f08356803f0024014801f00620a9401c83292dee068401140398052002400f803103921bc405380390db6107201cc029003e06f401183210c360a3418980608063000415540238052007c00486f1014e0084a7a852d0da6004c011804b199e093c0184023814e53d401182ab13ae093c16f81fd05222764227851d01ce01fa011c0a729ea00041278039004600c46684039977600c61ab82df03f9008e0118b47169a0d441d04023846e0d342f3802319ce33fc66682c305be336a011c3a10d3a2c64676402193aa008465f401f8052002429694f50de2007c93c963d00461f0401c80312cd61f4c107815701fe2ee201cc2a500120bb444b84e700160b9a011c0290a5614b4004984900461b6cb0b94ed30da05ca011d4f50062055c247401f80aa018ca7a963d075a502407585d30dde1a5c1ef81288013002400f80232cd64fa403c4023803e002401c824f00b200a4295852d0de259ac3e0802327d21f4cb7b800b09ce1a7a011c89729ea49e4b1e966b00624fa40114039803e0024014803927b604f4080808d82061a5c374832e8073002417e801f005214ac296803900f34abc20c40638c323a8c2364055a55e036406280bf0c320234ba84039a9ea612401c80d90db65464b2496170482194c93c963d03962c2c0a0903f22ca45748b08eeb077500e6a7a92792c7a008c018d4f52c923efa011c3db09d6023c26b8adc803f002400f8023033e068401880010a5614b417e80790de2029c16f84c3275200e2018c0290012008c0d0801f03920a9414c806102ee067c018832100a9018630d925680ab093c37880a729ea14ac296806105be0fdc0fe80550071018603c81c905321bc405394f50a5614b4030806309d600e49fb80fe80c724f407f406183920a6437880a70a560184882948900c602441ef869703290246296835680c700845f7406180aa0b9c0f785a3015a459a02ac2d127ee0782011c01f00120724378802929ea400c9578211004601541529409053203ac9e080ff2e9626ba02ac009003e00a429586f1000254bc953807880470024957801f03921bc4053802929ea14ac36981a50186009c0469751065e1b8433082a5254e13b417e80010a26140c1f0808f145618cc516401f8012071c37880a70052007c957803b037a10f40138023011a0ed409082cd065d00eeacf95a90d2e0afa00fc0090de2029c01494f50a5614b40cf81a130925b3412782a505be07f401c962105ae018400f822103862e840a9913d01fe02b201cc08f09ae36bc0108a12801300a4004803b00c600e4ad481ba8073002401c805500c600a4a7a95a92b265724910927905be01d403983dd0b56023c57a8af915ee16348b3406380aa00a401c80090de2018c000818313ca53d44f1834b00960e844ef40798da62872031c26912f5015601d803900520154776811080ab00a400486f10d6a0154a97864d0caa182c32081ff2c2e14c403683a71d41015601d8029037200e40048224807701e401c80290da600ec03195f12e76015429886a90a0a435202ac05526821864ba84063805200ec00486f10d6a1b4c00081b700c6) (ReplayFast.packedGroup 6 0x15c013c0270181015e05796b7004e5c5a009c00b015e012408c80570026018604d8acc8027004c51f405780161d6202ac07700de1232026c5fd1a05012e4e0899f143e288c0358a20809300ec00089da8027004c4e2403b801602ba019c00b27210076000804915d22b4c5618a9903622bfa009ca3b199212a44f8400b801200cc683800b006600245a7400b80660de400580130012015c127803b2b5e0074025803d00aa019caa0939d2aba14c467783a305ba11cc92d85850c56204c3d3943d1965012ead7800b0066004c0048aef00ce55045648ad906a62c0a00ec03b00ae00cc1bc800b00260024295801d0f822bbcad7954128ce3a3c0bd8f49013e2b6200ec52b037e00ecad78057049e00cc1bc834d0016004c004803d00aa4e74aae95410746043400e403b80ae093c0198379001600ec0098009009600f402a8067273a33bc67c83a30b2a54dcb8e804d0ff217fc301852d0f5a50f46808cb3277a331202ac5b919920d4c69b404d807600cc0048067273a14c467c83a308e654dc3f7862a809700cc026400b80660de4005835b00a9002e0198009169e0024019801300760de4ad7800b0096015c152967f06ce01840fd82cf069a018caa88d8a80c70a9435985950bc21d840f182e305da0e1c3c686350d0e1a342df8ca480c337cc6518b85069a178202bc03306f20156000804d80122ad2021d849018d002e019837900120b0401983790012002c5d196cb0c76365a01dc0091a1600ce02680430076340c0198055156100ce01d8033193501561ad800106810136019804300762d741ad81ad135100ce01d8d03008600cc5a5836b0d8e0cc430082390db205842f48403296e1d5c40889110f0207da019c36b00861b1c198803b1a06180402682390726120c36c81610bd252dc0198757122236241c583872652165c2cc815101a21dda026c04d00762e62026c03b1a06010c19881fb0d8e2d2c1b5860104720e4c24186d902c217a4a5b954f006620444888d8907160e1c20992d30b2e16640688310808700ec68184d9008600ec5588001049e5ac436885c50112013402b8055195d015e19b834d16b901563318f78809b0134000404b88465b2c2dc40438076010cb58824f0359010e01d8ab10076340c021800100960b3c026d71f042e23ba025cb5d1a4e10ac68b4043995e058459e86dd173100ee01d8b49009a56bc01d804306d6095a021c04d2b5e00ec5a2804300962ce4c19971f16350136025803b0d8e3a7459c803b16920dac198803b2b5a213493f877d132e0dac76d8b428097010c000803b132d010e52e803b80760134021835b0095010e026803b001256bc021824f1d3a39ccb3f96b10b8a172402a805700c2018c10b971f035e0a44167806908f211b488f812e80d30b3c334967f06ce3a742ef82a52b5e511c1c2825110a252240f182d70e2a05a42a8807d1d1211da031d67f1ce60d9c0b5817d288e213493f8ad315ee0a2c57f406186aa1a6433f886c80b35f8ca9982071245015ead78b072b5e085cb8f8291059e447c5214055ab5e085402680432cfe0d9c74e85df054a00ec3448cfb09324a52021c03b05fa30d41788042809b00ec0268c9880870d1c8a3403b8c021a2402a83670076010c10a88690cd2015c0f54043807601541b68061048e081453b403b80c601542f38601009a002401d8c25068e21a410a95af080601a201dc06300aa179c300804d0012093c02185cb0da2016442887ed0076189c2ca821480870154004804d0bce010c034c85100b1018e02a83670bce18040268689001208d4021885100c20854434866903d6016402bd67f00ad01860218851106601541b683670bce0134344800900b21a8c1a08001075a29dc545866d30b65e5c2c28aad24b656740304059a56e0db45da95f700b200f40e8405986ce1a2400b80931919010e02a836d06ce179c300804d00121acc3ae87ed0c4e1a742c28595042a17d433d95af24b60cc40f1825300b2325c5da95f70c2e1684030959d040e0b741658341013e00f464586992a66014c308804280c3185c404951480b3496c33d85f50d661a8cace83410002027c5568a771542185cbf1857f07665e142d640558bce18040268689001256b4b70856110a2215410a85850b3e16743ae86ff2b5e496c19885410806078c1c38959071608ec12982f105ee0154351805780622a2a02ac09701a206fc61288bf05ba1c1c1a093230e32063c083837b035e3df2026c36b0472013430095ad2dc2214410a803b2b5d013611c89e1155e0c14344803d099a33a436e956f197e181c3078cfb063a2f12022c6890c0216542f687e50e2a20543dd403b8bce0cc40ef40398612037a013c14302ce12946fb80012c7a4e44bd683bd004e49e4b2784b8806b0d6c00087c1229e0d6c2d29717244211c2016c1c5144500a60e481c720ca069489d8fad008a44fc296852b226244dc067845101de1c6438e87bf227613d41f9847d0fa21c8c89b8ff1006a053c078870700524494b848057022a0ac40a140298426013c2028f2f227a44ac2cf83be80470024379402189025ffa00fc20b2f0d00765a78cef1966067439b943c801715ec004c6f1001200840058aaf003a2782005c02300420024378801f1a12008c37880210012007c5588ceb014e33045a582390bc6002c35884350d86)))) (q (q (ReplayFast.packedGroup 6 0xc68240178006334a008c137034a05ac0e381c923223f2c78f91d3005257bc0908065003a141412784c10a5e100400b8011019644fc7c8863f08765b5402484372a860b52008c1a51f960204008930e802f148400b819902fd004600187192bde04dc090824f1e3e01942608401232205ac01384a5034a3f2c00882312302046c10540118fa21e4c8e5919102d6133491891b707d2154c1e584fd07220554016916900221164b1288eb06a22572014d1d3034a3f2c2668029009614bc067845101de141427087190e3a46dc3c987bf07ce591c3d1847b072246a42118116805346440b5802903ae009c0189168805300bc29681c92bb205ac25c8049005100be296816b03160724aec80410a7e1bac32a8e51005d01060eb918100820612025c03323850126001933b010e03aa011c049004600249dd93390d2e58f4025978300da4b349ed404bac7a5764bc14049804600249dd93390d2e069c275978307f614ba011c1670092141c011404980120dd400f40458a660e5429a4023801244fa010c0030042008c8e9402180760114024802115521ed455197ed155a2ac401cc633155d008601d8045009217c400080210a421644649835519d6339c44f884310061fb414f8ce88043000c01d80450a0a012424d8021197214dc3478607277e0c3401c8bbf1926329c92c809f229e008c7c840218076011428280490002093c9ce83a30be2101c9f288430e2a1eaca1e8021194232349af8355042a32f49aa8cc08043000c01d80450a0a0124000824f273a0e8c2f893e510861eaca1e87ed00421804969847300465ffa010c003195a008c010404983b600ea022c0030da601142b680f70a2d011600186d3008a276407b8aa6808b000c1a786d301ea276c07b8aa88077000c5a68045169e2d24300803b00962cf42438485009200d452e8293168e1a3c41f8b3924b20bec2d280508093000c022804914b9012e0018b4d008a2d3c5a49553168500ee01a8003169a01145a78b490bc600ec5a08b4325062cf40238b470c662d2a024c0f7132d011e0ec929307ae0ff201dc0030076011602280092e01011602180092571010e004801e80772d3c5a68b4327722d2a01bd46f28a22d2a01ad7010067000c011401180060042005c6810015007e001801e805f000c00089bb06c2460448090ae805b400c017832e804f06cc0cc81d0803b04d478f836730620054080801d22d244fc143837f01ca093c8c0805f0a0a14bc01b958b09ca4e748e591d508021a8402889fd1c9d007617e82d330164604a048684802b430489f83832bc645a2009ccab28763282005d1f92f0a036a001c003001602bc1ae839b2301000e0058545008a00ec00980030106278c01d8013008a000c00a80831376002c2fc868909522744b8081e7236603e44ce4015802a011401d800b0a9a010a001c027007600d400e8049002a011400980330016015c15591811376011c02682bd21b2000c8a9802d0d12012a02bc03b05f901360548ffa80973bcc15a82bd2e4e436441680032ec21a9a01ac01d0076002c0009181069a0d2452d4027803a0054022803b0016153402b8034803b0054022803b0016009c00e804381ae00d64dd89ed0666288a00ec03b004e0cc40198015008e01140098493003a26ec01a89f706d60a7402589f6806b00ec4dd80450952274200ec013006a00ec0138015008a00cc0d681a90086007201ac027008a00ec01a81ad0076000454780450952013201ac9bb13d20ccc5054027804e274c0058035227d009e005809b008a00cc013803b002a26ec00981cf08220cc402285eb074a01843ef87dd0e2a1eac3e182a323e24914214842d00b6109442e89a907ea166c069824325d9018601d80151376004c0e7804500c226a402189a680c325ecbd4973d074a17ac208849303ca0d0438188a100f61fe404e80990f5a1f1c21484b107e6043c23e834302e1011601d825a802b005400580670a5d005601d825b00c61a2401d80150cfa011403089bb0026073c24986650d5e00cc00582f11e365d1c8b481652b1a439415b8767105660248f2406380c213646814061802a19f402281cf0076002c030811304d606b2030c0130016026c01d800101062a3a026c03b0002004c0418ab6809715d432140458076002c01980150cfa1d643e48045009646a2022c473009a0494093806103f6011403185291a2e30f40358b5080c3340c68a84a91899012e239804d074a0852022c047024a049c0318044802b002c01d80bb006600ec030804700164cc42398013009613d42948015039e5adc1f580b904b617ec52284b504aa290a00ac03b00160052031c36b024e548c2f7870116d1011661e8b51008a345a026cca30a9e01340318c3f1a6a34c44348b5480c70dac0b08b452a462e0a025c03300164cc403087c900165eb4005803b0066153c06b804a80c3002c998803300ce012409684c48093002c01d80ba80871804bb4402781fa2d12009c03b0026012401980630086332401381868087002c033959b008614e2013c10b00d2002c8c0835d094a009c030406980d22cbc1a489a280d30d341a389ba80c701245804043801658641ae804300e10186005806112f5015e13291808027004c0858a3e802700cc0248013001602bc05d80672b36031c29940138016004c05780bb1992) (q (ReplayFast.packedGroup 5 0x129400c800d00061a4a006c04d06ea00340214019803a0184681803328a220ec00c804d13620d9c0218ce90616326200ccd07094a007400989e08017002c00c935f23f24d2411683b71106130c286871f02de0cea005d35d23f24d24116801926be0bac8fc9349045a0edc2d5800b0ad6058c4af400ba3f24d2411681f3004a0edc005833b0576122c0514019a3f207bc9a4822d076e17dc00c862d0986127c205805325561114071850d009d00668fc81ef0d02047408f80530031006e011804c80271b4c00980030a31004e036805f0026199c03086bf10821fac34480370d4a161455487b5154650ec00d403780da017c009806115521ed4551806b0706011c00dc0391559004e03083c9002609b45e28001033213bc03096e9054a1a24333803b2f1216ec1c382ed00360b9c0f1845c8037541c88080628027000436986890cce01841b3803710821fac009817f033213bc0bb801b0d4a01c42c2805919cd006e000819902ee05ac2778061006e211439c88410fd60a941768383032e0434173801b19ce1a6402c85cd0b0a01740a681ef19c9006e1d08ce88027018401b88410fd60db434487b500262ee40398383008e006a039c6670d4a1614a1d801b81922f0a009c061000200dc422873910821fac01d82a50cce0664277816b02ee01cc00d86a50b0a016465e8ccd06121324009401b8be2000403082ed0706065c8ec810d05ce078c22e85c1003632d41848ca280e700040cc816b00c20d9c01b88450e7221043f582a50cce159403882ed07060e840cb810d05ce485c17d8cbe80e30004b8f86a70d4a4e0427a8585042a01c42758033002101c6127968f05a201be019916880db017c675862f0f6a06b466f8ab103ea0184036816b198233442648caf283a0c240f697b5178d01b60cc8034808f50ec94983d7044e011c05b83b109d600cc0ac90c080d709b45574069801a009a02dc04d0012141402d40678002009a031c0330a6501861a781d280bf00cc00f4027804e010e02181d1132e01044e885f104720ce4a37833f107626ec9068bdb0536098202bc17b068901360049351001260c402b8051009a00f44f04057955e01360049831000e013435a80570dd614cc3228051038e00f44ec89d113c63b648c9918b099e134427b91852092275c9d484c680af0024c18800700ae14ca02dc0230a65015e0049737227d01460049710809b0024b1b4047808e0802025c10528ce12e2024d055002b00548c881a70a650046c1880110a6500561b39831026a0054008c19f00224222001c00301ed01060018362805f000c64e402d800633b2014c0031565009e00189e4803b) (ReplayFast.packedGroup 4 0xfec2258213002e112424083d308be06f4b28800f0446485c74082e72d9a0034b4395c10aba39f401a400fa3223f2c0248f9122d243ecb21814704c6003a00bc529009a000c27583fb089651f40e38001049e015401f83db247a00ac0b6812305ce5eb40f18d65042a5bbc00b4027850600d2012c63d0b6a14ca011c00b004e014405e401b85fa006c037402180ce002200ec1670285006601a800900660dc400f4009801600240288ab500322ac43448a8b0052178c5589411108e1bfc42087eb00c200cc17891e509ea14cc0df838e8013002454f4019801600cc158802900c2006400e913f0b4a24bc42187ed0a6614d402284f508e608a41118ab10c56439487d941f0b2a07a200ec7c1227d002601d802100120072010c02900161dec1828cef0086010402b401d860a007a00dc0310759006612f9700802b006cbf8400d8cb20192005c00d199e00740108d07155e0064005897b003a002c0068ae919d21ed4589805b15ee163cc1e400b8066002c0268051004a00cc00580510da633a4006801d004634ccb6f870a801733a4006801d001628843da8dfe80171124674801d002a000c5288443145a4a1482c80611412213400586f9262a290a00ac505002a00fa012c05b00d1008e0068ae917ee53ac6ff401988de32fa006caaf003a))) (q (ReplayFast.packedGroup 3 0x5ffc0014007805a004c6774005800214d4297801d0012007c0e482a5053244fa000c009000214cc00280070005001600085332fe20014006810504923c7c31e4005800214ccbf884e3001e00140da400f800214cc006d10111c900062948001001e4eec0018017001a068c08081a12fde51f427596cd07f6112c3388026801b003c9dd80030d3214a40e481c700221964006804b097210e431b86172e010046001801109d9005e00793bb000614a400080110a525fbcbef947d09d6128c1fd85b10895003e0078101058a14a4008c1a70021003e0e3800f2bc644fa007c0190a5207240e38001049e0134001947d09d6) (q (ReplayFast.packedGroup 2 0x2c019800500060c14010824f001200f4000955900260034a6180b5000d000e001800f0021004e35a80150d2e0b62008c061005d003e00d83312e025c7c0044003a302001400d824f059a000c35a8051001200f40c486970049000e00d80050002017c0078009000600d4aac94c30331003e004800d8002) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34268 : (runProg 6 (evenMask 217) (s34268,get4 s34268 0) p34268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h27 h32 h46 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34268 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7135,(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R Z4840 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1857 68),(R Z5281 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R Z5786 u124 124),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4108 u15 15) u120 120),(R (R Z7388 u46 46) u110 110),(R u1 Z186 1)⟩,⟨Z1175,(R Z4931 u15 15),Z1175,Z1175⟩,⟨(R u112 Z2058 112),Z5407,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2980 121),Z6118,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R Z7635 u24 24),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5033 u15 15) u109 109) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2267 u48 48),(R (R Z5502 u27 27) u91 91),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3341,Z6634,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4740 u15 15) u78 78),(R (R (R Z7765 u46 46) u64 64) u110 110),(R Z651 u109 109)⟩,⟨(R u32 Z1609 32),(R (R Z5153 u86 86) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2663,(R Z5685 u109 109),Z2663,Z2663⟩,⟨Z3594,(R (R Z6865 u46 46) u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,Z7196,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z4864 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),(R Z5310 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2865,(R Z5814 u124 124),Z2865,Z2865⟩⟩,⟨⟨Z250,Z4234,(R (R Z7440 u46 46) u110 110),Z250⟩,⟨(R u57 Z1254 57),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),(R (R Z5443 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,(R Z6246 u24 24),Z3072,Z3072⟩⟩,⟨⟨(R Z487 u78 78),Z4535,(R Z7658 u24 24),(R Z487 u78 78)⟩,⟨Z1481,(R (R Z5065 u86 86) u109 109),Z1481,Z1481⟩,⟨Z2415,(R Z5534 u109 109),Z2415,Z2415⟩,⟨Z3413,Z6716,Z3413,Z3413⟩⟩,⟨⟨Z733,(R (R Z4759 u78 78) u86 86),Z7806,Z733⟩,⟨Z1706,(R Z5182 u86 86),Z1706,Z1706⟩,⟨Z2696,(R Z5713 u120 120),Z2696,Z2696⟩,⟨Z3647,Z6940,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R Z7245 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4889 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1973,Z5334,Z1973,Z1973⟩,⟨(R u57 Z2928 57),(R Z5858 u120 120),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z329,(R (R Z4322 u27 27) u91 91),(R (R (R Z7485 u46 46) u64 64) u110 110),Z329⟩,⟨Z1311,(R Z4973 u15 15),Z1311,Z1311⟩,⟨(R Z2183 u110 110),(R (R (R Z5461 u27 27) u91 91) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6382,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R Z4606 u120 120),(R (R Z7685 u24 24) u111 111),Z546⟩,⟨Z1508,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5557,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R Z6752 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u32 Z770 32),(R Z4789 u78 78),(R (R Z7838 u46 46) u110 110),(R u32 Z770 32)⟩,⟨Z1764,(R (R Z5216 u27 27) u91 91),Z1764,Z1764⟩,⟨(R u53 Z2735 53),(R Z5731 u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3708,Z7010,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7332 u24 24),(R u68 Z162 68)⟩,⟨Z1143,(R (R Z4909 u15 15) u86 86),Z1143,Z1143⟩,⟨Z2013,Z5373,Z2013,Z2013⟩,⟨(R u121 Z2944 121),(R (R Z6014 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4356 u27 27) u91 91) u120 120),(R (R Z7557 u46 46) u110 110),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z5008 u15 15) u120 120),Z1335,Z1335⟩,⟨Z2224,(R (R Z5479 u27 27) u91 91),Z2224,Z2224⟩,⟨Z3242,(R (R (R Z6478 u24 24) u46 46) u110 110),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z586 68),Z4686,(R (R Z7723 u46 46) u110 110),(R u68 Z586 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5114 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2610,Z5662,Z2610,Z2610⟩,⟨Z3534,(R Z6819 u24 24),Z3534,Z3534⟩⟩,⟨⟨Z859,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z859,Z859⟩,⟨Z1817,(R Z5255 u124 124),Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z5760,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3739,Z7073,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R (R Z7159 u46 46) u110 110),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),(R (R Z4845 u78 78) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5286 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),(R (R Z5793 u109 109) u124 124),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4118 u15 15),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u65 Z208 65)⟩,⟨Z1179,(R Z4936 u15 15),Z1179,Z1179⟩,⟨(R u112 Z2067 112),(R Z5416 u124 124),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3000 57),Z6150,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4482 u109 109),(R Z7641 u24 24),(R u65 Z431 65)⟩,⟨Z1459,(R (R Z5044 u15 15) u124 124),Z1459,Z1459⟩,⟨(R u112 Z2275 112),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3355,Z6654,Z3355,Z3355⟩⟩,⟨⟨Z657,(R (R Z4745 u15 15) u78 78),(R (R Z7787 u46 46) u110 110),Z657⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5160 u86 86),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2668,(R Z5695 u124 124),Z2668,Z2668⟩,⟨Z3614,(R (R Z6874 u46 46) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7205,(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4870 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R (R Z5316 u27 27) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z5825 u109 109) u124 124),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4245,Z7451,(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R (R Z5448 u27 27) u91 91),Z2140,Z2140⟩,⟨(R Z3078 u64 64),Z6274,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z493,Z4546,(R Z7667 u24 24),Z493⟩,⟨Z1496,(R Z5074 u86 86),Z1496,Z1496⟩,⟨(R u112 Z2498 112),Z5540,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3424,Z6725,Z3424,Z3424⟩⟩,⟨⟨Z739,(R (R (R Z4765 u78 78) u86 86) u124 124),(R (R (R Z7814 u46 46) u64 64) u110 110),Z739⟩,⟨Z1735,(R (R Z5193 u27 27) u91 91),Z1735,Z1735⟩,⟨(R Z2716 u124 124),(R Z5717 u109 109),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3674,(R Z6971 u24 24),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R Z7264 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z5355 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2932 121),(R (R Z5863 u120 120) u124 124),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R (R Z4330 u27 27) u91 91),(R Z7502 u24 24),Z334⟩,⟨Z1317,(R Z4978 u15 15),Z1317,Z1317⟩,⟨(R Z2187 u110 110),(R (R (R Z5465 u27 27) u91 91) u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3205 u110 110),Z6422,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4611 u124 124),Z7695,(R u4 Z555 4)⟩,⟨(R u32 Z1512 32),(R (R (R (R Z5098 u27 27) u86 86) u91 91) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2560,(R (R Z5563 u109 109) u124 124),Z2560,Z2560⟩,⟨Z3489,(R Z6767 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4795 u78 78) u120 120),(R (R Z7844 u46 46) u110 110),(R u112 Z793 112)⟩,⟨Z1788,(R (R Z5220 u27 27) u91 91),Z1788,Z1788⟩,⟨(R u117 Z2740 117),Z5742,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3715,(R (R (R Z7031 u46 46) u110 110) u111 111),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4032 u78 78),(R Z7341 u24 24),(R u68 Z166 68)⟩,⟨(R Z1153 u24 24),(R (R (R Z4913 u15 15) u86 86) u109 109),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u111 111),Z5380,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2948 57),Z6034,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4361 u27 27) u91 91),(R Z7567 u24 24),(R u68 Z379 68)⟩,⟨Z1339,(R (R Z5017 u15 15) u120 120),Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3259,Z6514,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z592 68),Z4702,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u68 Z592 68)⟩,⟨(R u32 Z1555 32),(R (R Z5135 u86 86) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,Z5671,Z2634,Z2634⟩,⟨Z3559,(R (R (R Z6825 u24 24) u46 46) u110 110),Z3559,Z3559⟩⟩,⟨⟨Z888,(R Z4814 u78 78),Z888,Z888⟩,⟨(R u4 Z1827 4),(R Z5260 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R Z5766 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3754,(R (R Z7091 u46 46) u110 110),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R (R Z7168 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R Z4849 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R Z5290 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z5804 u124 124),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4158 u86 86) u109 109),(R Z7423 u24 24),(R u65 Z218 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4941 u15 15),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),(R (R Z5422 u27 27) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3011 57),Z6206,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z452,(R Z4503 u124 124),(R Z7645 u24 24),Z452⟩,⟨Z1471,(R (R Z5052 u15 15) u120 120),Z1471,Z1471⟩,⟨Z2310,(R Z5524 u109 109),Z2310,Z2310⟩,⟨Z3375,(R (R Z6674 u46 46) u110 110),Z3375,Z3375⟩⟩,⟨⟨Z664,(R (R Z4750 u15 15) u78 78),(R (R (R Z7793 u46 46) u64 64) u110 110),Z664⟩,⟨Z1659,(R Z5164 u86 86),Z1659,Z1659⟩,⟨Z2673,Z5700,Z2673,Z2673⟩,⟨Z3619,(R (R (R Z6880 u46 46) u64 64) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R (R Z7234 u24 24) u46 46) u110 110),Z35⟩,⟨(R u68 Z1015 68),(R Z4874 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R (R Z5321 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u57 Z2916 57),(R Z5830 u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4273,Z7466,(R Z306 u15 15)⟩,⟨Z1288,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1288,Z1288⟩,⟨(R Z2161 u46 46),(R (R Z5452 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6302 u24 24),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4551,(R (R (R Z7674 u24 24) u46 46) u110 110),(R (R Z519 u15 15) u27 27)⟩,⟨Z1500,(R (R Z5084 u86 86) u120 120),Z1500,Z1500⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z5545,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,⟨Z3430,Z6733,Z3430,Z3430⟩⟩,⟨⟨Z748,(R Z4773 u78 78),Z7821,Z748⟩,⟨Z1749,(R Z5205 u124 124),Z1749,Z1749⟩,⟨(R u53 Z2722 53),(R Z5722 u124 124),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3683,(R Z6980 u24 24),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R Z7286 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R (R Z4900 u78 78) u120 120),Z1093,Z1093⟩,⟨Z1986,Z5363,Z1986,Z1986⟩,⟨(R u121 Z2936 121),(R (R Z5869 u120 120) u124 124),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7510 u24 24),(R u4 Z345 4)⟩,⟨Z1325,(R Z4997 u15 15),Z1325,Z1325⟩,⟨Z2196,(R (R (R Z5470 u27 27) u91 91) u124 124),Z2196,Z2196⟩,⟨(R Z3209 u110 110),Z6442,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4631 u109 109),(R (R Z7708 u46 46) u110 110),(R u4 Z563 4)⟩,⟨(R u32 Z1516 32),(R Z5103 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2585,(R Z5582 u120 120),Z2585,Z2585⟩,⟨Z3501,Z6783,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R (R Z7849 u46 46) u110 110) u111 111),(R u1 Z825 1)⟩,⟨Z1799,Z5226,Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z5749 u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,Z7048,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4064 u15 15) u27 27) u91 91),(R Z7352 u64 64),(R u68 Z170 68)⟩,⟨Z1160,(R (R Z4919 u15 15) u86 86),Z1160,Z1160⟩,⟨(R Z2029 u111 111),(R Z5386 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2952 57),Z6058,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4366 u27 27) u91 91),(R (R Z7593 u46 46) u110 110),(R u1 Z392 1)⟩,⟨(R u32 Z1407 32),(R (R Z5021 u15 15) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2240 u111 111),(R (R Z5494 u27 27) u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u112 Z3293 112),(R (R Z6519 u46 46) u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4722 u124 124),Z7739,(R Z620 u15 15)⟩,⟨Z1593,(R Z5139 u86 86),Z1593,Z1593⟩,⟨Z2645,(R Z5676 u120 120),Z2645,Z2645⟩,⟨Z3568,Z6831,Z3568,Z3568⟩⟩,⟨⟨Z905,(R (R Z4818 u78 78) u109 109),Z905,Z905⟩,⟨(R u4 Z1834 4),(R Z5265 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),(R Z5776 u124 124),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,(R (R (R Z7114 u24 24) u46 46) u110 110),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R (R Z7184 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z4856 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z5303 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),Z5809,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z238,(R Z4182 u86 86),(R (R Z7431 u24 24) u111 111),Z238⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z4948 u15 15) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2102 57),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R Z6222 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z466,Z4518,(R Z7650 u24 24),Z466⟩,⟨Z1475,(R Z5056 u15 15),Z1475,Z1475⟩,⟨(R Z2320 u46 46),Z5530,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R (R Z6694 u46 46) u110 110),Z3385,Z3385⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4754 u78 78) u86 86),(R Z7800 u111 111),(R Z676 u46 46)⟩,⟨(R u65 Z1692 65),(R (R (R Z5169 u86 86) u109 109) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,(R Z5705 u124 124),Z2679,Z2679⟩,⟨Z3637,Z6904,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,Z7240,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R (R Z5325 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u57 Z2921 57),(R (R Z5836 u109 109) u124 124),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z321,(R Z4298 u120 120),Z7477,Z321⟩,⟨Z1300,(R Z4968 u15 15),Z1300,Z1300⟩,⟨Z2176,(R (R (R Z5456 u27 27) u91 91) u109 109),Z2176,Z2176⟩,⟨Z3158,(R Z6354 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R Z540 u91 91),Z4582,(R (R Z7681 u24 24) u64 64),(R Z540 u91 91)⟩,⟨(R u32 Z1504 32),(R (R (R Z5088 u27 27) u86 86) u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z5551 u109 109),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3456,Z6739,Z3456,Z3456⟩⟩,⟨⟨(R Z755 u111 111),(R Z4782 u78 78),(R Z7830 u111 111),(R Z755 u111 111)⟩,⟨Z1760,(R (R Z5211 u27 27) u91 91),Z1760,Z1760⟩,⟨(R u53 Z2728 53),(R Z5727 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R Z6989 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3950,Z7297,(R u4 Z156 4)⟩,⟨(R Z1100 u24 24),(R (R Z4904 u15 15) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2004,Z5368,Z2004,Z2004⟩,⟨(R u121 Z2940 121),(R Z5982 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4349 u27 27) u91 91),(R Z7521 u64 64),(R u68 Z365 68)⟩,⟨Z1329,(R Z5001 u15 15),Z1329,Z1329⟩,⟨Z2212,(R (R Z5475 u27 27) u91 91),Z2212,Z2212⟩,⟨(R Z3233 u64 64),(R Z6466 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4674,(R (R Z7714 u46 46) u110 110),(R u68 Z577 68)⟩,⟨Z1520,(R (R Z5107 u86 86) u109 109),Z1520,Z1520⟩,⟨Z2605,Z5586,Z2605,Z2605⟩,⟨Z3528,Z6798,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R Z5232 u124 124),Z1813,Z1813⟩,⟨(R u117 Z2750 117),Z5756,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3733,(R (R Z7064 u46 46) u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4088 u15 15),(R (R Z7373 u46 46) u110 110),(R u68 Z174 68)⟩,⟨Z1164,(R Z4925 u15 15),Z1164,Z1164⟩,⟨Z2040,(R (R Z5394 u109 109) u124 124),Z2040,Z2040⟩,⟨(R u57 Z2956 57),(R (R Z6086 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u109 109),(R (R Z7623 u46 46) u110 110),(R u65 Z415 65)⟩,⟨(R Z1418 u27 27),(R (R Z5026 u15 15) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2256,(R (R Z5498 u27 27) u91 91),Z2256,Z2256⟩,⟨Z3331,Z6562,Z3331,Z3331⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4735 u15 15) u78 78),(R (R Z7755 u46 46) u110 110),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5145 u86 86) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2658,(R Z5681 u109 109),Z2658,Z2658⟩,⟨Z3586,(R (R Z6844 u46 46) u110 110),Z3586,Z3586⟩⟩,⟨⟨(R Z915 u86 86),(R Z4824 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),Z5275,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),Z5781,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3782,(R (R Z7124 u46 46) u110 110),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R (R Z7141 u46 46) u110 110),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4841 u78 78) u109 109),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z5282 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R Z5787 u124 124),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4110 u15 15) u124 124),(R Z7391 u64 64),(R u65 Z202 65)⟩,⟨Z1176,(R (R Z4933 u15 15) u120 120),Z1176,Z1176⟩,⟨Z2060,Z5410,Z2060,Z2060⟩,⟨(R u121 Z2981 121),Z6126,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4470,(R Z7637 u24 24),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5035 u15 15) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2268 u48 48),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3351,(R (R Z6638 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z653,(R (R Z4741 u15 15) u78 78),(R Z7773 u111 111),Z653⟩,⟨(R u32 Z1612 32),(R (R Z5154 u86 86) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,(R Z5686 u109 109),Z2665,Z2665⟩,⟨Z3595,(R (R Z6870 u46 46) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7197,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z4865 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5311 u124 124),Z1924,Z1924⟩,⟨Z2871,(R Z5815 u124 124),Z2871,Z2871⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4238 u120 120),Z7444,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1256 u27 27),(R (R (R Z4955 u15 15) u27 27) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u121 Z2125 121),(R (R Z5444 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3073 u64 64),Z6250,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4538 u120 120),(R (R Z7659 u24 24) u64 64),(R Z488 u78 78)⟩,⟨Z1485,(R (R Z5069 u86 86) u120 120),Z1485,Z1485⟩,⟨Z2418,Z5536,Z2418,Z2418⟩,⟨Z3415,(R Z6719 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z734,(R (R (R Z4760 u78 78) u86 86) u109 109),Z7810,Z734⟩,⟨Z1712,(R (R Z5189 u86 86) u120 120),Z1712,Z1712⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5714 u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3651,(R (R Z6942 u46 46) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z7246,Z88⟩,⟨(R u53 Z1043 53),(R (R Z4890 u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1974 u110 110),Z5338,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2929 57),(R Z5859 u120 120),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z330,(R (R Z4326 u27 27) u91 91),(R (R Z7487 u64 64) u111 111),Z330⟩,⟨Z1313,(R (R Z4975 u15 15) u120 120),Z1313,Z1313⟩,⟨(R Z2184 u110 110),(R (R Z5462 u27 27) u91 91),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3183 u46 46),(R (R Z6386 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4608 u120 120),(R (R (R Z7686 u24 24) u64 64) u111 111),(R u4 Z548 4)⟩,⟨Z1509,(R (R (R (R Z5094 u27 27) u86 86) u91 91) u109 109),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5558,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z6753,Z3472,Z3472⟩⟩,⟨⟨(R u32 Z772 32),(R Z4790 u78 78),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u32 Z772 32)⟩,⟨Z1765,(R (R Z5217 u27 27) u91 91),Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z5738,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3710,(R Z7013 u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4016 u78 78),(R Z7335 u24 24),(R u68 Z163 68)⟩,⟨Z1146,(R (R Z4910 u15 15) u86 86),Z1146,Z1146⟩,⟨Z2016,Z5376,Z2016,Z2016⟩,⟨(R u121 Z2945 121),(R (R Z6016 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4357 u27 27) u91 91) u124 124),(R (R Z7562 u46 46) u110 110),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5009 u15 15) u124 124),Z1336,Z1336⟩,⟨Z2225,(R (R Z5480 u27 27) u91 91),Z2225,Z2225⟩,⟨Z3244,(R Z6486 u24 24),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z587 68),Z4690,(R Z7724 u111 111),(R u68 Z587 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5127 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2611,Z5666,Z2611,Z2611⟩,⟨Z3536,(R Z6821 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z864,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z864,Z864⟩,⟨Z1818,Z5256,Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R Z5763 u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3741,Z7077,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R (R Z7163 u46 46) u110 110),(R u1 Z12 1)⟩,⟨Z966,(R (R Z4846 u78 78) u124 124),Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z5287 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),(R Z5794 u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4120 u15 15),(R (R Z7407 u46 46) u110 110),(R u65 Z212 65)⟩,⟨Z1180,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R (R Z5419 u27 27) u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3001 57),(R (R Z6154 u46 46) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z436,Z4490,(R (R Z7642 u24 24) u64 64),Z436⟩,⟨Z1464,(R (R Z5048 u15 15) u124 124),Z1464,Z1464⟩,⟨(R u112 Z2279 112),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3357,(R (R Z6658 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z658,(R (R Z4746 u15 15) u78 78),(R Z7790 u64 64),Z658⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R Z5161 u86 86) u120 120),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨Z2670,Z5697,Z2670,Z2670⟩,⟨Z3615,(R Z6877 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R (R Z7211 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4871 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),(R (R Z5317 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z5827 u109 109),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨Z281,Z4246,Z7455,Z281⟩,⟨(R u121 Z1279 121),(R (R (R Z4960 u15 15) u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R (R Z5449 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6278 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4548,(R (R (R Z7669 u24 24) u46 46) u110 110),(R (R Z514 u15 15) u27 27)⟩,⟨Z1497,(R Z5078 u86 86),Z1497,Z1497⟩,⟨(R u112 Z2499 112),Z5541,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3425,(R (R Z6727 u46 46) u110 110),Z3425,Z3425⟩⟩,⟨⟨Z742,(R (R Z4766 u78 78) u86 86),(R (R Z7816 u64 64) u111 111),Z742⟩,⟨Z1743,Z5198,Z1743,Z1743⟩,⟨(R (R Z2717 u120 120) u124 124),Z5719,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3675,(R Z6976 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R (R Z7279 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z5357,Z1981,Z1981⟩,⟨(R u121 Z2933 121),(R Z5864 u120 120),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4333 u27 27) u91 91),(R Z7506 u24 24),(R u4 Z335 4)⟩,⟨Z1319,(R Z4993 u15 15),Z1319,Z1319⟩,⟨(R Z2188 u110 110),(R (R Z5467 u27 27) u91 91),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3206,Z6426,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z557 4),(R Z4612 u124 124),(R Z7696 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1513 32),(R (R (R (R Z5099 u27 27) u86 86) u91 91) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2576,(R Z5564 u109 109),Z2576,Z2576⟩,⟨Z3495,Z6769,Z3495,Z3495⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4796 u78 78) u124 124),(R (R (R Z7845 u46 46) u64 64) u110 110),(R (R Z805 u78 78) u96 96)⟩,⟨Z1790,(R (R Z5221 u27 27) u91 91),Z1790,Z1790⟩,⟨(R u117 Z2741 117),(R Z5744 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3719,(R (R (R Z7033 u46 46) u64 64) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4034 u78 78) u120 120),(R (R Z7342 u24 24) u64 64),(R u68 Z167 68)⟩,⟨(R Z1154 u24 24),(R (R Z4915 u15 15) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2026,Z5381,Z2026,Z2026⟩,⟨(R u57 Z2949 57),Z6038,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z384,(R (R Z4362 u27 27) u91 91),(R (R (R Z7574 u24 24) u46 46) u110 110),Z384⟩,⟨Z1340,(R (R Z5018 u15 15) u124 124),Z1340,Z1340⟩,⟨(R Z2237 u111 111),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3260 u111 111),Z6515,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z599,(R Z4714 u120 120),(R (R Z7731 u64 64) u111 111),Z599⟩,⟨(R u32 Z1557 32),(R Z5136 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,(R Z5672 u109 109),Z2635,Z2635⟩,⟨Z3560,(R (R Z6826 u24 24) u111 111),Z3560,Z3560⟩⟩,⟨⟨Z892,(R Z4815 u78 78),Z892,Z892⟩,⟨(R u4 Z1828 4),Z5262,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R Z5767 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R Z7107 u24 24),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R (R (R Z7169 u46 46) u64 64) u110 110),(R u1 Z17 1)⟩,⟨Z970,(R Z4850 u78 78),Z970,Z970⟩,⟨(R u53 Z1885 53),Z5298,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z5806,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4166 u86 86),(R Z7424 u24 24),(R u65 Z219 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4942 u15 15),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u57 Z2089 57),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3013 57),Z6210,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z459,Z4506,(R Z7646 u24 24),Z459⟩,⟨Z1472,(R (R Z5053 u15 15) u120 120),Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z5526,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,(R Z6678 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z666,(R (R Z4751 u78 78) u86 86),(R (R Z7795 u64 64) u111 111),Z666⟩,⟨(R u1 Z1663 1),(R (R Z5166 u86 86) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,Z5701,Z2675,Z2675⟩,⟨Z3620,(R (R Z6882 u64 64) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R Z7236 u24 24),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4875 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,(R (R Z5322 u27 27) u91 91),Z1957,Z1957⟩,⟨(R u57 Z2917 57),(R (R Z5833 u109 109) u120 120),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z315,Z4275,(R (R Z7470 u46 46) u110 110),Z315⟩,⟨Z1290,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1290,Z1290⟩,⟨Z2164,(R (R Z5453 u27 27) u91 91),Z2164,Z2164⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6334 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z523,Z4566,(R (R Z7675 u24 24) u111 111),Z523⟩,⟨(R u32 Z1501 32),(R (R Z5085 u86 86) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z5547 u120 120),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3446,Z6734,Z3446,Z3446⟩⟩,⟨⟨Z752,(R Z4774 u78 78),(R (R (R Z7827 u46 46) u110 110) u111 111),Z752⟩,⟨Z1750,Z5206,Z1750,Z1750⟩,⟨(R u53 Z2724 53),Z5723,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3684,Z6985,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R (R (R Z7287 u46 46) u110 110) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u24 24),(R (R Z4901 u78 78) u124 124),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1995,Z5364,Z1995,Z1995⟩,⟨(R u121 Z2937 121),Z5954,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4339 u27 27) u91 91) u109 109),(R (R Z7511 u24 24) u64 64),(R u4 Z347 4)⟩,⟨Z1326,(R (R Z4998 u15 15) u120 120),Z1326,Z1326⟩,⟨Z2198,(R (R Z5471 u27 27) u91 91),Z2198,Z2198⟩,⟨Z3211,(R Z6450 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4634 u109 109) u120 120),(R Z7711 u64 64),(R u4 Z564 4)⟩,⟨Z1517,(R Z5104 u86 86),Z1517,Z1517⟩,⟨Z2598,(R Z5583 u120 120),Z2598,Z2598⟩,⟨Z3503,Z6784,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R u1 Z828 1)⟩,⟨Z1802,(R Z5227 u109 109),Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z5750 u124 124),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R (R Z7049 u46 46) u110 110),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4076 u15 15),Z7353,(R u68 Z171 68)⟩,⟨Z1161,(R (R Z4920 u15 15) u86 86),Z1161,Z1161⟩,⟨Z2030,Z5389,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z6074,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4367 u27 27) u91 91),(R (R Z7608 u46 46) u110 110),(R u1 Z395 1)⟩,⟨Z1409,(R Z5023 u15 15),Z1409,Z1409⟩,⟨(R Z2241 u111 111),(R (R (R Z5495 u27 27) u91 91) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6529 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4726 u124 124),(R (R Z7744 u46 46) u110 110),(R Z621 u15 15)⟩,⟨Z1594,(R (R Z5140 u86 86) u109 109),Z1594,Z1594⟩,⟨Z2647,(R Z5677 u124 124),Z2647,Z2647⟩,⟨Z3570,Z6833,Z3570,Z3570⟩⟩,⟨⟨(R Z911 u86 86),(R Z4820 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),Z5266,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),Z5778,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3776,(R Z7116 u24 24),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7190 u24 24),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4859 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z5304 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),(R (R Z5811 u120 120) u124 124),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z242,(R (R Z4194 u27 27) u91 91),(R Z7432 u24 24),Z242⟩,⟨Z1235,(R (R Z4949 u15 15) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6226,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z470,Z4520,(R (R Z7651 u24 24) u64 64),Z470⟩,⟨Z1476,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1476,Z1476⟩,⟨Z2321,Z5531,Z2321,Z2321⟩,⟨Z3386,(R (R (R Z6697 u46 46) u64 64) u110 110),Z3386,Z3386⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4756 u78 78) u86 86),Z7801,(R Z677 u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5170 u86 86) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,(R Z5706 u124 124),Z2681,Z2681⟩,⟨Z3641,(R (R Z6928 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,Z7241,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1969,(R (R Z5326 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u57 Z2922 57),(R Z5854 u124 124),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z322,(R Z4302 u124 124),(R (R Z7479 u46 46) u110 110),Z322⟩,⟨Z1302,(R Z4969 u15 15),Z1302,Z1302⟩,⟨Z2177,(R (R Z5458 u27 27) u91 91),Z2177,Z2177⟩,⟨(R (R Z3179 u46 46) u64 64),Z6374,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4590 u109 109),(R (R (R (R Z7682 u24 24) u46 46) u110 110) u111 111),(R Z543 u91 91)⟩,⟨Z1505,(R (R (R Z5090 u27 27) u86 86) u91 91),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5553,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,Z6740,Z3458,Z3458⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4784 u27 27) u78 78) u91 91),(R (R Z7831 u64 64) u111 111),(R Z756 u111 111)⟩,⟨Z1761,(R (R Z5212 u27 27) u91 91),Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R (R Z5728 u109 109) u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z7001,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3954,(R (R Z7303 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4905 u15 15) u86 86),Z1101,Z1101⟩,⟨Z2007,(R Z5369 u120 120),Z2007,Z2007⟩,⟨(R u121 Z2941 121),Z6002,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4350 u27 27) u91 91),Z7533,(R u68 Z366 68)⟩,⟨Z1330,(R Z5002 u15 15),Z1330,Z1330⟩,⟨Z2215,(R (R Z5476 u27 27) u91 91),Z2215,Z2215⟩,⟨(R Z3234 u64 64),(R Z6469 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4676,(R Z7715 u111 111),(R u68 Z580 68)⟩,⟨Z1533,(R (R Z5111 u86 86) u120 120),Z1533,Z1533⟩,⟨Z2607,Z5657,Z2607,Z2607⟩,⟨Z3530,(R (R Z6802 u46 46) u110 110),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5233,Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z5757 u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3735,(R Z7070 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4092 u15 15) u109 109),(R (R Z7379 u46 46) u110 110),Z175⟩,⟨Z1165,(R Z4927 u15 15),Z1165,Z1165⟩,⟨(R Z2052 u48 48),(R Z5395 u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2977 121),Z6094,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u65 Z418 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5028 u15 15),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2263 u48 48),(R (R (R Z5499 u27 27) u91 91) u120 120),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3333,(R (R Z6586 u46 46) u110 110),Z3333,Z3333⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R (R Z7759 u46 46) u110 110),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5146 u86 86),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2660,(R Z5682 u109 109),Z2660,Z2660⟩,⟨Z3589,(R (R Z6852 u46 46) u110 110),Z3589,Z3589⟩⟩,⟨⟨(R Z916 u86 86),(R Z4825 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1851 68),(R Z5277 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z5783 u120 120) u124 124),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3783,(R Z7127 u64 64),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3791,(R (R Z7148 u46 46) u110 110),(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R Z4843 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),Z5283,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R Z5791 u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4112 u15 15) u124 124),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u65 Z206 65)⟩,⟨Z1177,(R (R Z4934 u15 15) u124 124),Z1177,Z1177⟩,⟨(R u112 Z2061 112),(R Z5414 u120 120),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2982 121),Z6142,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R (R (R Z7639 u24 24) u46 46) u110 110),(R u65 Z428 65)⟩,⟨Z1447,(R Z5042 u15 15),Z1447,Z1447⟩,⟨(R u112 Z2269 112),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R Z6642 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z654,(R (R Z4742 u15 15) u78 78),(R Z7781 u64 64),Z654⟩,⟨(R u32 Z1618 32),(R Z5156 u86 86),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2666,Z5693,Z2666,Z2666⟩,⟨Z3596,Z6872,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R (R Z7198 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4866 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R (R Z5313 u27 27) u91 91),Z1928,Z1928⟩,⟨(R Z2880 u64 64),(R Z5823 u109 109),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4242 u124 124),Z7447,(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),(R (R (R Z4956 u15 15) u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R (R Z5445 u27 27) u91 91),Z2136,Z2136⟩,⟨(R Z3074 u64 64),Z6266,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4542 u124 124),(R (R (R Z7663 u24 24) u46 46) u110 110),(R Z491 u78 78)⟩,⟨Z1487,(R (R Z5070 u86 86) u124 124),Z1487,Z1487⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5538 u120 120),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3417,Z6722,Z3417,Z3417⟩⟩,⟨⟨Z736,(R (R Z4763 u78 78) u86 86),(R (R (R Z7812 u46 46) u110 110) u111 111),Z736⟩,⟨Z1729,(R (R Z5190 u86 86) u124 124),Z1729,Z1729⟩,⟨(R (R Z2714 u120 120) u124 124),Z5715,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3671,Z6953,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R (R Z7253 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u110 110),Z5352,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2930 121),(R Z5860 u124 124),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z332,(R (R Z4328 u27 27) u91 91),(R (R Z7497 u46 46) u110 110),Z332⟩,⟨Z1314,(R (R Z4976 u15 15) u124 124),Z1314,Z1314⟩,⟨(R Z2185 u110 110),(R (R Z5463 u27 27) u91 91),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3197,Z6394,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z551 4),(R Z4609 u124 124),Z7691,(R u4 Z551 4)⟩,⟨Z1510,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5560 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,(R (R Z6760 u46 46) u110 110),Z3475,Z3475⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4791 u78 78) u109 109),(R (R Z7841 u64 64) u111 111),(R (R Z780 u15 15) u48 48)⟩,⟨Z1782,(R (R (R Z5218 u27 27) u91 91) u120 120),Z1782,Z1782⟩,⟨(R u117 Z2737 117),(R Z5739 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3712,(R (R Z7018 u46 46) u110 110),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4026 u78 78),(R (R (R Z7339 u24 24) u46 46) u110 110),(R u68 Z164 68)⟩,⟨(R Z1151 u24 24),(R (R Z4911 u15 15) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2022,(R Z5378 u120 120),Z2022,Z2022⟩,⟨Z2946,Z6022,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u68 Z377 68)⟩,⟨Z1337,(R Z5011 u15 15),Z1337,Z1337⟩,⟨Z2230,(R (R (R Z5482 u27 27) u91 91) u109 109),Z2230,Z2230⟩,⟨Z3246,(R (R Z6489 u24 24) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z589 68),Z4692,(R (R (R Z7727 u46 46) u110 110) u111 111),(R u68 Z589 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5129 u86 86),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2613,Z5667,Z2613,Z2613⟩,⟨Z3540,(R Z6822 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z882,(R (R (R Z4811 u27 27) u78 78) u91 91),Z882,Z882⟩,⟨(R u4 Z1822 4),Z5258,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R (R Z5764 u109 109) u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3750,(R (R Z7078 u46 46) u110 110),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R Z7166 u64 64),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z4847 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R (R Z5288 u109 109) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z5802,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4122 u86 86),(R Z7411 u24 24),(R u65 Z213 65)⟩,⟨Z1181,(R Z4938 u15 15),Z1181,Z1181⟩,⟨(R Z2079 u120 120),(R (R Z5420 u27 27) u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3002 57),Z6170,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R Z4498 u120 120),(R Z7643 u24 24),Z440⟩,⟨Z1469,(R Z5049 u15 15),Z1469,Z1469⟩,⟨(R u112 Z2281 112),(R (R Z5508 u27 27) u91 91),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3359,(R Z6662 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z660,(R (R (R Z4747 u15 15) u78 78) u120 120),(R (R (R Z7791 u46 46) u110 110) u111 111),Z660⟩,⟨(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R Z5162 u86 86) u124 124),(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R u32 (R Z1631 u24 24) 32) u64 64)⟩,⟨Z2671,(R Z5698 u120 120),Z2671,Z2671⟩,⟨Z3616,(R (R (R Z6878 u46 46) u110 110) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7220,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R (R Z5318 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R Z5828 u109 109) u120 120),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4254 u27 27) u91 91),(R (R Z7457 u46 46) u110 110),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R (R (R Z4961 u15 15) u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),(R (R (R Z5450 u27 27) u91 91) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6280 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4549,(R (R Z7670 u24 24) u111 111),(R Z515 u15 15)⟩,⟨Z1498,(R Z5079 u86 86),Z1498,Z1498⟩,⟨(R u112 Z2500 112),Z5542,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3427,(R Z6728 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z743,(R (R Z4767 u78 78) u86 86),(R Z7817 u64 64),Z743⟩,⟨Z1744,(R Z5200 u109 109),Z1744,Z1744⟩,⟨(R (R Z2718 u120 120) u124 124),Z5720,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3677,(R (R (R Z6978 u24 24) u46 46) u110 110),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R (R Z7283 u46 46) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4896 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1982,(R Z5359 u120 120),Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R Z5866 u124 124),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4334 u27 27) u91 91),(R (R (R Z7508 u24 24) u46 46) u110 110),(R u4 Z339 4)⟩,⟨Z1320,(R (R Z4994 u15 15) u109 109),Z1320,Z1320⟩,⟨Z2189,(R (R Z5468 u27 27) u91 91),Z2189,Z2189⟩,⟨(R Z3207 u110 110),Z6430,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z560 4),Z4618,Z7699,(R u4 Z560 4)⟩,⟨(R u32 Z1514 32),(R (R (R Z5100 u27 27) u86 86) u91 91),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2581,(R Z5565 u109 109),Z2581,Z2581⟩,⟨Z3496,(R (R Z6775 u46 46) u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u1 Z814 1),(R Z4797 u78 78),(R (R Z7847 u64 64) u111 111),(R u1 Z814 1)⟩,⟨Z1796,Z5223,Z1796,Z1796⟩,⟨(R u117 Z2742 117),Z5745,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3722,Z7038,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4038 u78 78) u124 124),Z7345,(R u68 Z168 68)⟩,⟨Z1157,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1157,Z1157⟩,⟨(R Z2027 u111 111),(R Z5382 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2950 57),Z6046,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,(R (R Z4363 u27 27) u91 91),(R Z7576 u24 24),Z387⟩,⟨Z1394,(R Z5019 u15 15),Z1394,Z1394⟩,⟨(R Z2238 u111 111),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3261 u111 111),(R (R Z6517 u46 46) u110 110),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z606,(R Z4718 u120 120),Z7735,Z606⟩,⟨(R u32 Z1562 32),(R Z5137 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2639,Z5674,Z2639,Z2639⟩,⟨Z3564,(R Z6827 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z894,(R Z4816 u78 78),Z894,Z894⟩,⟨(R u4 Z1831 4),Z5263,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),Z5774,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3757,(R Z7108 u24 24),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R (R Z7171 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z4851 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),(R Z5299 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2844 117),(R Z5807 u120 120),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z225,(R (R Z4174 u86 86) u120 120),(R Z7428 u24 24),Z225⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4943 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z5425 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3036 121),Z6214,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z462,Z4507,(R (R (R Z7648 u24 24) u46 46) u110 110),Z462⟩,⟨Z1473,(R (R Z5054 u15 15) u124 124),Z1473,Z1473⟩,⟨(R Z2318 u46 46),(R Z5528 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,Z6682,Z3382,Z3382⟩⟩,⟨⟨Z669,(R (R Z4752 u78 78) u86 86),Z7797,Z669⟩,⟨(R u1 Z1672 1),(R (R Z5167 u86 86) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,(R (R Z5702 u120 120) u124 124),Z2677,Z2677⟩,⟨Z3633,Z6895,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3863,(R (R Z7237 u24 24) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4877 u78 78) u109 109),Z1023,Z1023⟩,⟨Z1962,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1962,Z1962⟩,⟨(R u57 Z2918 57),(R (R Z5834 u109 109) u120 120),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z316,(R Z4282 u109 109),(R (R Z7475 u46 46) u110 110),Z316⟩,⟨Z1294,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1294,Z1294⟩,⟨Z2166,(R (R Z5454 u27 27) u91 91),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6336 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z526,(R Z4574 u120 120),(R (R Z7677 u24 24) u64 64),Z526⟩,⟨(R u32 Z1502 32),(R Z5086 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R Z5548 u124 124),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨Z3454,(R Z6736 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4780 u78 78) u120 120),(R (R Z7828 u46 46) u110 110),(R Z753 u111 111)⟩,⟨Z1752,(R (R Z5208 u27 27) u91 91),Z1752,Z1752⟩,⟨(R u53 Z2725 53),Z5724,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3686,Z6986,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u4 Z152 4)⟩,⟨(R Z1098 u24 24),(R (R Z4902 u78 78) u124 124),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1998,(R Z5365 u109 109),Z1998,Z1998⟩,⟨(R u121 Z2938 121),Z5974,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4346 u27 27) u91 91),Z7512,(R u4 Z352 4)⟩,⟨Z1327,(R (R Z4999 u15 15) u124 124),Z1327,Z1327⟩,⟨Z2207,(R (R Z5472 u27 27) u91 91),Z2207,Z2207⟩,⟨Z3231,(R Z6454 u24 24),Z3231,Z3231⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4638 u109 109) u124 124),Z7712,(R u4 Z566 4)⟩,⟨Z1518,(R Z5105 u86 86),Z1518,Z1518⟩,⟨Z2600,(R Z5584 u124 124),Z2600,Z2600⟩,⟨Z3505,Z6787,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z840 65)⟩,⟨Z1805,Z5229,Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z5751 u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3730,Z7053,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4080 u15 15),(R (R Z7358 u46 46) u110 110),(R u68 Z172 68)⟩,⟨Z1162,(R Z4921 u15 15),Z1162,Z1162⟩,⟨Z2033,(R Z5391 u109 109),Z2033,Z2033⟩,⟨(R u57 Z2954 57),Z6078,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4373,(R Z7615 u111 111),(R u1 Z398 1)⟩,⟨(R u32 Z1412 32),(R Z5024 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2242,(R (R (R Z5496 u27 27) u91 91) u124 124),Z2242,Z2242⟩,⟨Z3317,Z6550,Z3317,Z3317⟩⟩,⟨⟨Z637,(R (R (R Z4733 u15 15) u78 78) u86 86),(R (R Z7750 u46 46) u110 110),Z637⟩,⟨Z1595,(R Z5143 u86 86),Z1595,Z1595⟩,⟨Z2648,Z5678,Z2648,Z2648⟩,⟨Z3581,(R (R Z6835 u46 46) u110 110),Z3581,Z3581⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4822 u78 78) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),Z5267,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),(R Z5779 u120 120),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3778,(R (R Z7117 u24 24) u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,Z7191,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z4860 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z5305,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R Z5812 u120 120),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z244,Z4210,(R (R Z7433 u24 24) u64 64),Z244⟩,⟨(R u57 Z1242 57),(R Z4951 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R (R Z5429 u27 27) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3061,Z6238,Z3061,Z3061⟩⟩,⟨⟨Z476,(R Z4522 u109 109),(R (R (R Z7656 u24 24) u46 46) u110 110),Z476⟩,⟨Z1478,(R Z5061 u86 86),Z1478,Z1478⟩,⟨Z2412,Z5532,Z2412,Z2412⟩,⟨Z3390,(R (R (R Z6698 u46 46) u64 64) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4757 u78 78) u86 86),Z7803,(R Z678 u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5171 u86 86) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z5711,Z2683,Z2683⟩,⟨Z3644,(R Z6934 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,Z7243,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z4881 u78 78) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1971 u110 110),Z5328,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2926 57),Z5855,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z327,(R (R Z4314 u27 27) u91 91),(R (R (R Z7483 u46 46) u110 110) u111 111),Z327⟩,⟨Z1305,(R Z4970 u15 15),Z1305,Z1305⟩,⟨Z2178,(R (R Z5459 u27 27) u91 91),Z2178,Z2178⟩,⟨(R Z3180 u64 64),Z6377,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4598,(R (R (R Z7683 u24 24) u46 46) u110 110),(R Z544 u91 91)⟩,⟨Z1506,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5555 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,(R (R Z6744 u46 46) u110 110),Z3469,Z3469⟩⟩,⟨⟨(R Z757 u111 111),(R Z4785 u78 78),Z7835,(R Z757 u111 111)⟩,⟨Z1762,(R (R Z5213 u27 27) u91 91),Z1762,Z1762⟩,⟨(R u53 Z2731 53),(R (R Z5729 u109 109) u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3692,(R (R Z7005 u46 46) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3979 u78 78) u86 86),(R (R Z7316 u46 46) u110 110),(R u68 Z160 68)⟩,⟨(R Z1102 u24 24),(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2009,(R Z5370 u124 124),Z2009,Z2009⟩,⟨(R u121 Z2942 121),Z6006,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4351 u27 27) u91 91),(R (R Z7542 u46 46) u110 110),(R u68 Z367 68)⟩,⟨Z1331,(R Z5003 u15 15),Z1331,Z1331⟩,⟨Z2217,(R (R (R Z5477 u27 27) u91 91) u120 120),Z2217,Z2217⟩,⟨(R Z3235 u64 64),(R Z6474 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4678 u120 120),(R (R Z7719 u46 46) u110 110),(R u68 Z581 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5112 u86 86) u124 124),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2608,(R Z5660 u124 124),Z2608,Z2608⟩,⟨Z3531,(R (R Z6814 u46 46) u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z5234,Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z5758 u124 124),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3737,Z7071,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4104 u15 15),(R (R Z7384 u46 46) u110 110),(R u1 Z176 1)⟩,⟨Z1169,(R Z4928 u15 15),Z1169,Z1169⟩,⟨(R Z2055 u48 48),(R Z5396 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2978 121),Z6106,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4406 u120 120),(R Z7633 u24 24),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5030 u15 15) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),(R (R (R Z5500 u27 27) u91 91) u124 124),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3337,(R (R Z6614 u46 46) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4737 u15 15) u78 78),(R (R (R Z7763 u46 46) u110 110) u111 111),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5147 u86 86),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2661,(R (R Z5683 u109 109) u120 120),Z2661,Z2661⟩,⟨Z3591,(R Z6853 u111 111),Z3591,Z3591⟩⟩,⟨⟨Z917,(R Z4838 u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5279,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z5784 u120 120),Z2806,Z2806⟩,⟨Z3784,Z7128,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R (R Z7154 u46 46) u110 110),(R u1 Z8 1)⟩,⟨Z956,(R Z4844 u78 78),Z956,Z956⟩,⟨(R u68 Z1862 68),Z5284,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R (R Z5792 u109 109) u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4116 u15 15),(R (R Z7393 u46 46) u110 110),(R u65 Z207 65)⟩,⟨Z1178,(R Z4935 u15 15),Z1178,Z1178⟩,⟨(R u112 Z2065 112),(R Z5415 u124 124),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z6146,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4478,(R (R Z7640 u24 24) u111 111),(R u65 Z430 65)⟩,⟨Z1453,(R (R Z5043 u15 15) u120 120),Z1453,Z1453⟩,⟨(R u112 Z2273 112),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3353,Z6646,Z3353,Z3353⟩⟩,⟨⟨Z655,(R (R (R Z4743 u15 15) u78 78) u109 109),(R (R Z7783 u46 46) u110 110),Z655⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R Z5157 u86 86) u109 109),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨Z2667,(R Z5694 u120 120),Z2667,Z2667⟩,⟨Z3613,(R Z6873 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,Z7204,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z4867 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R (R Z5315 u27 27) u91 91),Z1937,Z1937⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R Z5824 u109 109) u120 120),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4243 u124 124),(R (R Z7449 u46 46) u110 110),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,(R (R (R Z5446 u27 27) u91 91) u109 109),Z2138,Z2138⟩,⟨(R Z3075 u64 64),Z6270,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4543 u124 124),(R (R Z7666 u24 24) u64 64),(R Z492 u78 78)⟩,⟨Z1495,(R (R (R Z5073 u27 27) u86 86) u91 91),Z1495,Z1495⟩,⟨(R u112 Z2497 112),(R Z5539 u124 124),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3422,Z6724,Z3422,Z3422⟩⟩,⟨⟨Z737,(R (R (R Z4764 u78 78) u86 86) u120 120),(R (R Z7813 u46 46) u110 110),Z737⟩,⟨Z1734,(R (R Z5191 u86 86) u124 124),Z1734,Z1734⟩,⟨(R Z2715 u120 120),Z5716,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3672,Z6964,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R (R Z7261 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4893 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u110 110),Z5354,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2931 121),(R Z5861 u124 124),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z333,(R (R Z4329 u27 27) u91 91),(R Z7501 u24 24),Z333⟩,⟨Z1316,(R Z4977 u15 15),Z1316,Z1316⟩,⟨Z2186,(R (R Z5464 u27 27) u91 91),Z2186,Z2186⟩,⟨Z3199,(R Z6402 u24 24),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z554 4),(R Z4610 u124 124),(R (R Z7693 u46 46) u110 110),(R u4 Z554 4)⟩,⟨(R u32 Z1511 32),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5562 u109 109) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,Z6764,Z3488,Z3488⟩⟩,⟨⟨(R u112 Z791 112),(R Z4793 u78 78),(R (R (R Z7843 u46 46) u110 110) u111 111),(R u112 Z791 112)⟩,⟨Z1787,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1787,Z1787⟩,⟨(R u117 Z2738 117),(R Z5740 u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R (R Z7023 u46 46) u110 110),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4028 u78 78),(R (R Z7340 u24 24) u111 111),(R u68 Z165 68)⟩,⟨(R Z1152 u24 24),(R (R Z4912 u15 15) u86 86),(R Z1152 u24 24),(R Z1152 u24 24)⟩,⟨(R Z2024 u111 111),(R Z5379 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2947 57),Z6030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4359 u27 27) u91 91) u124 124),(R (R Z7565 u64 64) u111 111),(R u68 Z378 68)⟩,⟨Z1338,(R Z5015 u15 15),Z1338,Z1338⟩,⟨Z2235,(R (R (R Z5483 u27 27) u91 91) u109 109),Z2235,Z2235⟩,⟨(R Z3258 u111 111),Z6513,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4694 u120 120),(R (R Z7728 u46 46) u110 110),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z5134 u86 86) u120 120),Z1553,Z1553⟩,⟨Z2623,(R Z5669 u124 124),Z2623,Z2623⟩,⟨Z3553,(R Z6823 u24 24),Z3553,Z3553⟩⟩,⟨⟨Z885,(R (R (R Z4812 u27 27) u78 78) u91 91),Z885,Z885⟩,⟨(R u4 Z1825 4),Z5259,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),(R (R Z5765 u109 109) u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3753,Z7087,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R (R (R Z7167 u46 46) u110 110) u111 111),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z4848 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5289 u109 109) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z5803 u120 120),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4130 u27 27) u86 86) u91 91),(R (R Z7419 u46 46) u110 110),(R u65 Z214 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4940 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2083,(R (R Z5421 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u57 Z3010 57),Z6182,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z450,(R Z4502 u124 124),(R Z7644 u24 24),Z450⟩,⟨Z1470,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1470,Z1470⟩,⟨(R Z2292 u124 124),Z5523,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3373,Z6666,Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R (R Z4748 u15 15) u78 78) u124 124),(R (R Z7792 u46 46) u110 110),Z663⟩,⟨(R (R u32 (R Z1632 u24 24) 32) u64 64),(R Z5163 u86 86),(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64)⟩,⟨Z2672,(R Z5699 u124 124),Z2672,Z2672⟩,⟨Z3617,(R (R Z6879 u46 46) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R (R Z7223 u46 46) u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1951,Z1951⟩,⟨(R u57 Z2914 57),(R (R Z5829 u109 109) u124 124),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4267,Z7462,(R Z303 u15 15)⟩,⟨(R Z1282 u91 91),(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2159 u46 46),(R (R (R Z5451 u27 27) u91 91) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6286,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4550,(R (R Z7672 u24 24) u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨Z1499,(R (R Z5080 u86 86) u109 109),Z1499,Z1499⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z5543 u109 109),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨Z3428,Z6732,Z3428,Z3428⟩⟩,⟨⟨Z745,(R (R (R Z4769 u27 27) u78 78) u91 91),(R (R Z7819 u46 46) u110 110),Z745⟩,⟨Z1746,Z5202,Z1746,Z1746⟩,⟨(R u53 Z2721 53),(R Z5721 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3682,(R (R Z6979 u24 24) u111 111),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,Z7285,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1082,Z1082⟩,⟨Z1984,Z5362,Z1984,Z1984⟩,⟨(R u121 Z2935 121),(R Z5867 u124 124),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4337 u27 27) u91 91) u109 109),(R (R Z7509 u24 24) u111 111),(R u4 Z341 4)⟩,⟨Z1322,(R Z4996 u15 15),Z1322,Z1322⟩,⟨Z2194,(R (R (R Z5469 u27 27) u91 91) u120 120),Z2194,Z2194⟩,⟨(R Z3208 u110 110),(R (R Z6434 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4626 u109 109),(R (R Z7701 u46 46) u110 110),(R u4 Z561 4)⟩,⟨(R u32 Z1515 32),(R (R (R Z5101 u27 27) u86 86) u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2582,Z5576,Z2582,Z2582⟩,⟨Z3498,(R Z6781 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),(R Z4798 u78 78),(R Z7848 u64 64),(R u1 Z817 1)⟩,⟨Z1797,Z5225,Z1797,Z1797⟩,⟨(R u117 Z2743 117),(R Z5748 u120 120),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3725,Z7042,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4062 u15 15) u27 27) u91 91),(R (R Z7349 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z1158,(R (R (R Z4918 u15 15) u86 86) u124 124),Z1158,Z1158⟩,⟨(R Z2028 u111 111),Z5385,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2951 57),(R Z6054 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4365 u27 27) u91 91),(R (R Z7584 u46 46) u110 110),(R u1 Z389 1)⟩,⟨(R u32 Z1406 32),(R Z5020 u15 15),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2239,(R (R (R Z5487 u27 27) u91 91) u109 109),Z2239,Z2239⟩,⟨(R Z3263 u111 111),(R (R Z6518 u46 46) u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z609,(R Z4721 u124 124),(R (R Z7737 u46 46) u110 110),Z609⟩,⟨Z1568,(R Z5138 u86 86),Z1568,Z1568⟩,⟨Z2644,Z5675,Z2644,Z2644⟩,⟨Z3566,(R (R Z6828 u24 24) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z899,(R Z4817 u78 78),Z899,Z899⟩,⟨(R u4 Z1833 4),(R Z5264 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z5775 u120 120),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,(R Z7112 u24 24),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7173,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z4855 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z5300 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),(R Z5808 u124 124),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,(R (R Z4178 u86 86) u124 124),(R (R (R Z7430 u24 24) u46 46) u110 110),Z228⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4946 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z5426 u27 27) u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3037 121),(R (R Z6218 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z464,Z4514,(R (R Z7649 u24 24) u111 111),Z464⟩,⟨Z1474,(R (R Z5055 u15 15) u124 124),Z1474,Z1474⟩,⟨(R Z2319 u46 46),(R Z5529 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R (R (R Z6690 u46 46) u110 110) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R (R Z7799 u46 46) u110 110),(R Z675 u46 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R Z5704 u120 120),Z2678,Z2678⟩,⟨Z3635,(R (R Z6897 u46 46) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,Z7238,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1963,Z1963⟩,⟨(R u57 Z2920 57),(R (R Z5835 u109 109) u124 124),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z317,Z4290,(R Z7476 u111 111),Z317⟩,⟨Z1296,(R Z4967 u15 15),Z1296,Z1296⟩,⟨Z2171,(R (R Z5455 u27 27) u91 91),Z2171,Z2171⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6350,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z532,(R Z4578 u124 124),(R (R (R Z7678 u24 24) u46 46) u110 110),Z532⟩,⟨(R u32 Z1503 32),(R Z5087 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z5550,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3455,Z6738,Z3455,Z3455⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4781 u78 78) u124 124),(R (R (R Z7829 u46 46) u64 64) u110 110),(R Z754 u111 111)⟩,⟨Z1755,(R (R Z5210 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u53 Z2726 53),(R Z5726 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3689,(R (R Z6988 u46 46) u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3930,(R Z7292 u64 64),(R u4 Z153 4)⟩,⟨(R Z1099 u24 24),(R Z4903 u78 78),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2003,Z5367,Z2003,Z2003⟩,⟨(R u121 Z2939 121),Z5978,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4347 u27 27) u91 91),(R (R Z7518 u46 46) u110 110),(R u68 Z361 68)⟩,⟨Z1328,(R Z5000 u15 15),Z1328,Z1328⟩,⟨Z2210,(R (R (R Z5473 u27 27) u91 91) u109 109),Z2210,Z2210⟩,⟨(R Z3232 u64 64),(R Z6465 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4647 u109 109),Z7713,(R u68 Z574 68)⟩,⟨Z1519,(R Z5106 u86 86),Z1519,Z1519⟩,⟨Z2602,(R Z5585 u124 124),Z2602,Z2602⟩,⟨Z3527,(R (R Z6789 u46 46) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4803 u27 27) u78 78) u91 91),(R (R Z7852 u64 64) u111 111),(R u65 Z843 65)⟩,⟨Z1808,(R Z5231 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z5755,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3732,Z7058,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4082 u15 15),(R (R Z7366 u46 46) u110 110),(R u68 Z173 68)⟩,⟨Z1163,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1163,Z1163⟩,⟨Z2036,(R (R Z5393 u109 109) u120 120),Z2036,Z2036⟩,⟨(R u57 Z2955 57),Z6082,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4375,(R (R Z7619 u46 46) u110 110),(R u1 Z404 1)⟩,⟨(R u32 Z1413 32),(R (R Z5025 u15 15) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2245,(R (R Z5497 u27 27) u91 91),Z2245,Z2245⟩,⟨Z3321,(R (R Z6554 u46 46) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z639,(R (R Z4734 u15 15) u78 78),(R Z7751 u111 111),Z639⟩,⟨Z1599,(R (R Z5144 u86 86) u120 120),Z1599,Z1599⟩,⟨Z2649,Z5679,Z2649,Z2649⟩,⟨Z3585,Z6839,Z3585,Z3585⟩⟩,⟨⟨Z914,(R (R Z4823 u78 78) u124 124),Z914,Z914⟩,⟨(R u4 Z1838 4),(R Z5273 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z5780 u124 124),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3780,Z7118,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z7192,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4862 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R (R Z5307 u120 120) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2857 u120 120),(R Z5813 u120 120),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z248,Z4230,Z7438,Z248⟩,⟨(R u57 Z1253 57),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2119 121),(R (R Z5430 u27 27) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3062,Z6242,Z3062,Z3062⟩⟩,⟨⟨Z482,Z4530,(R (R Z7657 u24 24) u111 111),Z482⟩,⟨Z1479,(R Z5063 u86 86),Z1479,Z1479⟩,⟨Z2413,Z5533,Z2413,Z2413⟩,⟨Z3412,(R (R (R Z6700 u46 46) u64 64) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z732,(R (R Z4758 u78 78) u86 86),(R Z7805 u111 111),Z732⟩,⟨(R u65 Z1703 65),(R (R Z5179 u86 86) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,Z5712,Z2684,Z2684⟩,⟨Z3645,Z6935,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R (R Z7244 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4882 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),Z5330,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2927 57),Z5856,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z328,(R (R Z4315 u27 27) u91 91),(R (R Z7484 u46 46) u110 110),Z328⟩,⟨Z1310,(R (R Z4971 u15 15) u109 109),Z1310,Z1310⟩,⟨Z2182,(R (R (R Z5460 u27 27) u91 91) u120 120),Z2182,Z2182⟩,⟨(R (R Z3181 u46 46) u64 64),Z6378,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4603,(R (R (R (R Z7684 u24 24) u46 46) u64 64) u110 110),(R Z545 u91 91)⟩,⟨Z1507,(R (R (R Z5092 u27 27) u86 86) u91 91),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5556 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,Z6749,Z3470,Z3470⟩⟩,⟨⟨Z758,(R Z4787 u78 78),(R (R (R Z7837 u46 46) u110 110) u111 111),Z758⟩,⟨Z1763,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1763,Z1763⟩,⟨(R u53 Z2732 53),(R Z5730 u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,Z7009,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7328 u46 46) u110 110),(R u68 Z161 68)⟩,⟨Z1129,(R (R Z4907 u15 15) u86 86),Z1129,Z1129⟩,⟨Z2010,Z5372,Z2010,Z2010⟩,⟨(R u121 Z2943 121),Z6010,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4354 u27 27) u91 91) u120 120),(R (R Z7553 u46 46) u110 110),(R u68 Z371 68)⟩,⟨Z1333,(R (R Z5004 u15 15) u109 109),Z1333,Z1333⟩,⟨Z2223,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2223,Z2223⟩,⟨Z3237,(R (R (R Z6477 u24 24) u46 46) u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z583 68),(R Z4682 u124 124),(R Z7720 u111 111),(R u68 Z583 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5113 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2609,Z5661,Z2609,Z2609⟩,⟨Z3533,(R Z6818 u24 24),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5248,Z1816,Z1816⟩,⟨Z2753,Z5759,Z2753,Z2753⟩,⟨Z3738,Z7072,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4106 u15 15) u120 120),(R Z7387 u64 64),(R u1 Z180 1)⟩,⟨Z1172,(R (R Z4929 u15 15) u109 109),Z1172,Z1172⟩,⟨(R Z2056 u48 48),(R Z5405 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2979 121),Z6114,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4412 u124 124),(R Z7634 u24 24),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5032 u15 15) u109 109) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2265 u48 48),(R (R Z5501 u27 27) u91 91),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3339,Z6630,Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4739 u15 15) u78 78),(R (R Z7764 u46 46) u110 110),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1607 32),(R (R Z5149 u86 86) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2662,(R (R Z5684 u109 109) u124 124),Z2662,Z2662⟩,⟨Z3593,(R (R Z6859 u46 46) u110 110),Z3593,Z3593⟩⟩,⟨⟨Z930,(R Z4839 u78 78),Z930,Z930⟩,⟨(R u68 Z1854 68),Z5280,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z5785 u120 120),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3786,(R (R Z7133 u46 46) u110 110),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34268 ok34268)
