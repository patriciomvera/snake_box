import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29539 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 86870344319004) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 7600869293167915466782) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 124807187365900) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 14899970208) (lf 16040730801) (lf 16040730801))) (node (node (lf 11476787339) (lf 1144008871808172037) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 7600977387255553949740) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 124807187578918) (lf 1744981) (lf 1744981)) (node (lf 16577667257) (lf 14899970236) (lf 16577667257) (lf 16577667257))) (node (node (lf 7748434236364146507923) (lf 1135023663256404052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 963869282075590708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 977398781112287384) (lf 846766899294666764) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162391)) (node (node (lf 88521357615247) (lf 963869282075574300) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840311491) (lf 9371873843126332932172) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 720660612841160726) (lf 15638257893) (lf 15638257893)) (lf 3424597))) (node (node (node (lf 1335443) (lf 116557292929052) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 7822338308443889827870) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 1022421578950361108) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 122060555976740) (lf 974931) (lf 974931))) (node (node (lf 43433863667727) (lf 1144009971319816197) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365801) (lf 9298122878036193493036) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 124807187726392) (lf 134705007206549) (lf 134705007206549)) (node (lf 208915598835820) (lf 14899789894) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 84022336846697872777953286) (lf 1144039658604183652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819259563) (lf 9371900851529957670964) (lf 12819259563) (lf 12819259563)) (node (lf 122609909481630) (lf 720660612304289806) (lf 122609909481630) (lf 122609909481630)) (lf 3375405)) (node (node (lf 7010483411371519295630) (lf 112156629106716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023109831) (lf 9372081008709192351820) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355938164704931299370) (lf 122060555862038) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3490139))) (node (node (node (lf 1171591) (lf 774706006386376734) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786292772) (lf 8486457123895660675102) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131406606491847) (lf 1022408385213284378) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007157) (lf 14899527718) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581174406) (lf 1144013270325116980) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3691405331) (lf 918829986595913774) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 1022435875957178438) (lf 135804653084887) (lf 135804653084887)) (lf 140204243271870)) (node (node (lf 5972893717) (lf 86867861291036) (lf 5972893717) (lf 5972893717)) (node (lf 8523341879) (lf 1135019264605519926) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 999895883829346318) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 11476983971) (lf 1144030862041055260) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 963886874932985940) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 12617728026) (lf 8389501005) (lf 8389501005)) (lf 3506535))) (node (node (node (lf 1253521) (lf 94566925910060) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 8486285994806401679404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448465) (lf 124809066578008) (lf 14027448465) (lf 14027448465)) (node (lf 16443416757) (lf 120958897029176) (lf 16443416757) (lf 16443416757))) (node (node (lf 11879587985) (lf 963882479503720524) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 9298086850338686091310) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1859804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 10671579283) (lf 1144008871808172060) (lf 10671579283) (lf 10671579283)) (node (lf 21475344432) (lf 1026938369496236086) (lf 21475344432) (lf 21475344432)) (node (lf 57731273252903) (lf 738678309751390228) (lf 57731273252903) (lf 57731273252903)) (lf 3260741)) (node (node (lf 1368103) (lf 774706000950558750) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 9371981935014948159574) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 122058140024888) (lf 7449927727) (lf 7449927727)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 94567060045852) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 9297969747952281223198) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 124809469067276) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 6789149506826970382372) (lf 15638077617) (lf 15638077617))) (node (node (lf 7453250302387237781643) (lf 810743599364210734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 8412634126500250615852) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308436063486623764) (lf 1022435873809694758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15638143161) (lf 7305793463174249873470) (lf 15638143161) (lf 15638143161))) (node (node (lf 83418980732527781374738436) (lf 117656804655190) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655849) (lf 1144013269854765108) (lf 3825655849) (lf 3825655849)) (node (lf 190221015138330) (lf 120958896668684) (lf 190221015138330) (lf 190221015138330)) (lf 3293463)) (node (node (lf 105014166282391) (lf 1135006070465789980) (lf 105014166282391) (lf 105014166282391)) (node (lf 7822338331541218279556) (lf 8486457149184428113996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908965) (lf 855771900197453846) (lf 1908965) (lf 1908965)) (lf 3424599))) (node (node (node (lf 106501) (lf 6442680327) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 8486421095098641645598) (lf 11611234467) (lf 11611234467)) (node (lf 100949364581849158054887438) (lf 15234924564) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13651122103079349665842) (lf 999895885439959078) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590043142) (lf 98964972421172) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 1135001672419639340) (lf 97318524526737) (lf 97318524526737)) (node (lf 9002984002601856041108) (lf 15235219512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104597409980) (lf 14899937368) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 118208171548823) (lf 1144040758115811430) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466222563482) (lf 9371909858729212428340) (lf 104466222563482) (lf 104466222563482)) (node (lf 193520556769360) (lf 891800696679612430) (lf 193520556769360) (lf 193520556769360)) (lf 3522861)) (node (node (lf 8191210140627843072142) (lf 1144026463994478620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466157489772093574) (lf 963883576398102606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 747685509408800794) (lf 1941675) (lf 1941675)) (lf 3408225))) (node (node (node (lf 335889) (lf 86870478733342) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 9298122870339612098590) (lf 103915728511147) (lf 103915728511147)) (node (lf 8191291231262545068174) (lf 1022431474957811738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852564565) (lf 12617908272) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473615) (lf 116557158711350) (lf 3288473615) (lf 3288473615)) (node (lf 1466531) (lf 95663954509870) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 15235334214) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 12416393367) (lf 1144001175226662940) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 113256140750902) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 12617629710) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522871)) (node (node (lf 55528357437477) (lf 1135024762163740700) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399365) (lf 1035944469373648980) (lf 14027399365) (lf 14027399365)) (node (lf 2072813) (lf 855774099891798052) (lf 2072813) (lf 2072813)) (lf 3391851))) (node (node (node (lf 1646745) (lf 954857687928700972) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 810742497369554988) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 1859744) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 118759604551736) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1144026464464650316) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 9298113871936450363438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 81373255860236) (lf 53332287348761) (lf 53332287348761)) (lf 3326221)) (node (node (lf 156132597514260) (lf 927837185984806940) (lf 156132597514260) (lf 156132597514260)) (node (lf 13356277955) (lf 125351037239350) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 855771900063236116) (lf 131407277777095) (lf 131407277777095)) (lf 3260743)) (node (node (lf 127005338427555) (lf 7895981169550786134046) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 1135033558256894048) (lf 13893197963) (lf 13893197963)) (node (lf 1958119) (lf 1540256) (lf 1958119) (lf 1958119)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 98964972404764) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 954849988058726430) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723101360) (lf 990888686051000356) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 81000833945388945089052676) (lf 927837189676056622) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458745999) (lf 9298086849239174463532) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307530389) (lf 1022418282294476848) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019664322756792) (lf 122060556189758) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 117110136316053) (lf 1144031962022789206) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 9298077846437966217268) (lf 12416622745) (lf 12416622745)) (node (lf 16913244372) (lf 999907978323214348) (lf 16913244372) (lf 16913244372)) (lf 3490077)) (node (node (lf 122608365609119) (lf 117653515976732) (lf 122608365609119) (lf 122608365609119)) (node (lf 8412670172896167501956) (lf 8412679180088710447180) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909421) (lf 122056529330198) (lf 909421) (lf 909421)) (lf 3211609))) (node (node (node (lf 1155205) (lf 126452897726492) (lf 1155205) (lf 1155205)) (node (lf 1433771) (lf 7896134291938117009438) (lf 1433771) (lf 1433771)) (node (lf 122609573945547) (lf 1022418280549646358) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007219) (lf 12617826342) (lf 2007219) (lf 2007219))) (node (node (lf 113810124972175) (lf 963869285364187188) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 9371972904725949218860) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 124808529936464) (lf 48934106488855) (lf 48934106488855)) (lf 210015244697710)) (node (node (lf 963853893275631750) (lf 774706000279355420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058221) (lf 9371981916323250487348) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 1044923084010487822) (lf 1859683) (lf 1859683)) (lf 3457327)) (node (node (lf 10805821592) (lf 1026933971449659420) (lf 10805821592) (lf 10805821592)) (node (lf 5436416071) (lf 9371909873022863589454) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 855771900465889306) (lf 1859787) (lf 1859787)) (lf 3375461))) (node (node (node (lf 1187975) (lf 1035914784640122910) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1144001175227203614) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 124805576917028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 107763951239216) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 126452763508790) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530148) (lf 1144009971319881774) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 1044959922079203408) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 14563877013) (lf 918828887084204060) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 1144027563506122806) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 107761669537806) (lf 128108474179749) (lf 128108474179749)) (lf 3408193)) (node (node (lf 125906229436579) (lf 138546787385372) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 9371981933915436531796) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 792724804620124198) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 1026915279751708677) (lf 1006739467) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 927836086473244716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 680003) (lf 1022421580024102948) (lf 680003) (lf 680003)) (node (lf 2089207) (lf 127555697705016) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1026933973664432206) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 9371909855430677545006) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 738678309214519308) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260687)) (node (node (lf 17044242358287) (lf 1026916379263352860) (lf 17044242358287) (lf 17044242358287)) (node (lf 14161600707) (lf 1135032458745249846) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 6789140490831622602772) (lf 131407143297191) (lf 131407143297191)) (lf 3457357)) (node (node (lf 1035923583082487942) (lf 9297933719155262193694) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 9372081021903331885156) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 120959433703492) (lf 17114718439) (lf 17114718439)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 9060139036) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 1035914782559354910) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 124805308383252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 990893084097576996) (lf 958563) (lf 958563))) (node (node (lf 918813498284261508) (lf 1035923580733145134) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 8412670155297269645356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771141) (lf 1022435874480783408) (lf 134704738771141) (lf 134704738771141)) (node (lf 208915598835820) (lf 122060556238916) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 954862087049461892) (lf 139646903238752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819341467) (lf 927840485727911988) (lf 12819341467) (lf 12819341467)) (node (lf 122609976598687) (lf 720657313769357326) (lf 122609976598687) (lf 122609976598687)) (lf 3522847)) (node (node (lf 122606218076303) (lf 138546787041308) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217785703672605851654) (lf 1135019264605683788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 101165136543766) (lf 909387) (lf 909387)) (lf 3359067))) (node (node (node (lf 122887) (lf 139646903238684) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 9298086841542593069086) (lf 1417261) (lf 1417261)) (node (lf 122609573945487) (lf 124809334931478) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859795) (lf 7305793449980110340134) (lf 1859795) (lf 1859795))) (node (node (lf 113811198828687) (lf 1035926879268028468) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691421747) (lf 7600869301964008489006) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 1022431477373730878) (lf 122610110882003) (lf 122610110882003)) (lf 1720444884563640382)) (node (node (lf 1677910037) (lf 918821190502694940) (lf 1677910037) (lf 1677910037)) (node (lf 138551150149804) (lf 963882476215304246) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 990883187016384526) (lf 1876195) (lf 1876195)) (lf 3391797)) (node (node (lf 2617548835) (lf 963886874261880860) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1144027563506270286) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1044923084815794202) (lf 1941613) (lf 1941613)) (lf 3539301))) (node (node (node (lf 1187973) (lf 1144001175697211422) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 9372080983420424912926) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 15235252384) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980549845) (lf 122060556075056) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026940559) (lf 139646903238710) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 918829987938271278) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1044959922616074328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913)) (node (node (lf 1269787) (lf 94564442800156) (lf 1269787) (lf 1269787)) (node (lf 4228325425) (lf 1035944469373550646) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 14765113358) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 1135033558256893980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 630859) (lf 1135024762163822678) (lf 630859) (lf 630859)) (node (lf 15906480301) (lf 120958091526192) (lf 15906480301) (lf 15906480301)) (lf 3506547))) (node (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 1026915279751790636) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 1044959919126413348) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 13289095238) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 1144027564110495822) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 9371972905825460846638) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 855771899526365196) (lf 14564384969) (lf 14564384969)) (lf 3195157)) (node (node (lf 1288063580369010710) (lf 98959670804508) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 55531042086981) (lf 1144052852273938486) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 12617678868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833)) (node (node (lf 3288670247) (lf 9297942726354516951070) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1022408384273760268) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 13288865862) (lf 17114718383) (lf 17114718383)) (lf 3441023))))) (node (node (node (node (node (lf 286731) (lf 86870478536732) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 7822230222052832739358) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1022425976460066828) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906709713) (lf 127558114082920) (lf 15906709713) (lf 15906709713))) (node (node (lf 13624270987) (lf 1144008872278605868) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 7822338316140471222316) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 1022421580158320678) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580633) (lf 1802428) (lf 16443580633) (lf 16443580633))) (node (node (lf 1220629) (lf 1144030862511161428) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 98962489393204) (lf 1515577) (lf 1515577)) (node (lf 23220338762) (lf 999889286625263628) (lf 23220338762) (lf 23220338762)) (lf 3211543)) (node (node (lf 105014166282395) (lf 98962489376796) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377182403) (lf 7896161338824648720460) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 738678309885607958) (lf 15638257893) (lf 15638257893)) (lf 3473749))) (node (node (node (lf 1597587) (lf 117656670355484) (lf 1597587) (lf 1597587)) (node (lf 3154468899) (lf 7896125284738862252062) (lf 3154468899) (lf 3154468899)) (node (lf 44535523106831) (lf 1022425976996937748) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 14765293604) (lf 974899) (lf 974899))) (node (node (lf 81604190059559036492267526) (lf 1144009971790233646) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 9371909854331165917228) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 1022421581366280248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208915598835820) (lf 122060556337232) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 84023517438318590189256710) (lf 1144039658738401380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259547) (lf 963869282746941492) (lf 12819259547) (lf 12819259547)) (node (lf 139652943757470) (lf 747685508603494414) (lf 139652943757470) (lf 139652943757470)) (lf 3391789)) (node (node (lf 8191075032088930599054) (lf 1026932871938015260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7896134315035445444742) (lf 954876377143345230) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 14765178902) (lf 1958125) (lf 1958125)) (lf 3539291))) (node (node (node (lf 1237127) (lf 783713205506916382) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 9298113863140357341214) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609439662223) (lf 1022418280818081818) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566565) (lf 990893084902883376) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600842271574514024582) (lf 1144013270459334708) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 927837185984872494) (lf 1482931) (lf 1482931)) (node (lf 122610110881943) (lf 124809335324742) (lf 122610110881943) (lf 122610110881943)) (lf 140203706269886)) (node (node (lf 5973155865) (lf 1026907583170199580) (lf 5973155865) (lf 5973155865)) (node (lf 4228243487) (lf 1144026463994478646) (lf 4228243487) (lf 4228243487)) (node (lf 57731139018789) (lf 96766553096206) (lf 57731139018789) (lf 57731139018789)) (lf 3408183)) (node (node (lf 12013854883) (lf 117654187327516) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 8486466160781729382484) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 122060555894810) (lf 8389500973) (lf 8389500973)) (lf 3539303))) (node (node (node (lf 1384593) (lf 918828890909671468) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 9297942734051098345516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432137) (lf 15235514528) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 12617973816) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 112159112298572) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 9371873826633658515502) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1859806) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 10671579275) (lf 810743593928343580) (lf 10671579275) (lf 10671579275)) (node (lf 21475295280) (lf 1035945568885194806) (lf 21475295280) (lf 21475295280)) (node (lf 108203214782563847118798918) (lf 747685509006147604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 56628540203047) (lf 7527046288075924013086) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 9372081014206750490710) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 12349341752) (lf 8523735119) (lf 8523735119)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666437472284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9371756724247253647390) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 15234859020) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723298000) (lf 7305658340891777351716) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1155085) (lf 95666437537838) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 9371864818334892130348) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 124809469280294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135256306680024) (lf 7969876249829001691198) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 83418980840614172431630340) (lf 1026938371710943318) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 7822338320538517733428) (lf 3825655833) (lf 3825655833)) (node (lf 139103053717709) (lf 12617613324) (lf 139103053717709) (lf 139103053717709)) (lf 3162395)) (node (node (lf 122606352326807) (lf 1144013269854748700) (lf 122606352326807) (lf 122606352326807)) (node (lf 8412634141899923931268) (lf 9298113888429124780108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 882793497961725974) (lf 15638241481) (lf 15638241481)) (lf 3473751))) (node (node (node (lf 172037) (lf 9060483100) (lf 172037) (lf 172037)) (node (lf 1417387) (lf 9298077834343338311710) (lf 1417387) (lf 1417387)) (node (lf 12322920481182758551566) (lf 1022401787874983958) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 96768163708966) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044522893318) (lf 918833288956182580) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702701) (lf 1144008871808598060) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 124807321976894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104597278908) (lf 1818844) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 118208171532435) (lf 1144040758250029158) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466222497946) (lf 1135006070466150452) (lf 104466222497946) (lf 104466222497946)) (node (lf 23623114840) (lf 936836692953399310) (lf 23623114840) (lf 23623114840)) (lf 3359023)) (node (node (lf 8191210140077751713934) (lf 954876376337989660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466157489704943750) (lf 8412679181188222074958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 792721505682587674) (lf 1958115) (lf 1958115)) (lf 3440993))) (node (node (node (lf 598057) (lf 918821194328277022) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 1026907583170740254) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 1022435873004388378) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564533) (lf 990896383437815856) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957263) (lf 116557292929078) (lf 5435957263) (lf 5435957263)) (node (lf 1466515) (lf 1026916379263418414) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 1022435876628267088) (lf 122609976631447) (lf 122609976631447)) (lf 3416479)) (node (node (lf 14563877015) (lf 783720896249823260) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672799) (lf 1026933971449659446) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 990896381156114446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881)) (node (node (lf 55528894341157) (lf 1144031961552699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 1135023662652194900) (lf 14564270277) (lf 14564270277)) (node (lf 1941709) (lf 120957286219812) (lf 1941709) (lf 1941709)) (lf 3457387))) (node (node (node (lf 1646761) (lf 954857688062918700) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 8412526040109193527340) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 1022408385884373028) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 122060556140600) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 1144026464598868044) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 9371900848231422787630) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 720658413146783756) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 156132597514252) (lf 954858784151683100) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624713411) (lf 138546787385398) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 120957017686036) (lf 131407277777063) (lf 131407277777063)) (lf 3342663)) (node (node (lf 783718705347707014) (lf 774706003769131038) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 927853687049044106) (lf 1144040757645852768) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2089199) (lf 120959031050302) (lf 2089199) (lf 2089199)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 98959536390151) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 963857187447685150) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 124809469083662) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857454665904) (lf 96768029491236) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 81000834017446539126980612) (lf 954858787440328750) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 9371873825534146887724) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330785941) (lf 1022421580829409328) (lf 121510330785941) (lf 121510330785941)) (node (lf 135255501242552) (lf 14765506622) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 810731505810817156) (lf 1144031962157006934) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 9371864822732938641460) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913244364) (lf 122060555780108) (lf 16913244364) (lf 16913244364)) (lf 3522845)) (node (node (lf 105014032031895) (lf 6442893340) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 8486466156383682871372) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 1044923084547358742) (lf 893027) (lf 893027)) (lf 3227993))) (node (node (node (lf 1220741) (lf 138547391594524) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 927828391100006430) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 124807187447830) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 990896382766727206) (lf 2023651) (lf 2023651))) (node (node (lf 113811198713999) (lf 98965106982964) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788998) (lf 15235514556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1720444884563640382)) (node (node (lf 963857191877664902) (lf 783713199668314140) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 10738581518) (lf 827491) (lf 827491)) (lf 3522863)) (node (node (lf 10805821584) (lf 1035941170838618140) (lf 10805821584) (lf 10805821584)) (node (lf 5973286983) (lf 1026933971449806926) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 891800697484918810) (lf 1859755) (lf 1859755)) (lf 3424613))) (node (node (node (lf 1253511) (lf 1035914784774340638) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 9298185920734395400222) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 124805711134758) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 108863462883376) (lf 2007253) (lf 2007253))) (node (node (lf 9731956877) (lf 126452897726518) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 7600977388355065577518) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068439) (lf 15235416144) (lf 135804653068439) (lf 135804653068439)) (lf 3383707)) (node (node (lf 12416458905) (lf 927836086473162780) (lf 12416458905) (lf 12416458905)) (node (lf 17114325151) (lf 963886874261880886) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 108861181181966) (lf 130307497435301) (lf 130307497435301)) (lf 3440961)) (node (node (lf 99517413531813) (lf 139646433230876) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 9372081013107238862932) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 828753601639153702) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 1812045835) (lf 1026915281966759980) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 954857684640120876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 679955) (lf 1022425978070679588) (lf 679955) (lf 679955)) (node (lf 2023655) (lf 120959031279678) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 1035941173053407310) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 1035923578652721198) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 747685508469276684) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293455)) (node (node (lf 34636696870935) (lf 1035923578652311580) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161633475) (lf 1144039658134208566) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 90169885884436) (lf 135805189808295) (lf 135805189808295)) (lf 3359055)) (node (node (lf 1035923583015338118) (lf 9371720695450234617886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 9372081023002843512934) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 13154648132) (lf 16040911055) (lf 16040911055)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 112159112134684) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1134993975837900830) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1022408384810631188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 101166076067876) (lf 958547) (lf 958547))) (node (node (lf 918828891447050372) (lf 1035923580867362862) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 9371900847131911159852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 124809469362224) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915598835820) (lf 14899773508) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 954862087250813060) (lf 139647037456480) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685041835) (lf 9371873829932193398836) (lf 12685041835) (lf 12685041835)) (node (lf 140202699579551) (lf 81373390077966) (lf 140202699579551) (lf 140202699579551)) (lf 3227943)) (node (node (lf 122608365592731) (lf 139646432886812) (lf 122608365592731) (lf 122608365592731)) (node (lf 98531217821732469624815622) (lf 1144026463994642508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 120958896750614) (lf 909355) (lf 909355)) (lf 3391835))) (node (node (node (lf 188423) (lf 139646432673799) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 9371873817837565493278) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 124809469149206) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859763) (lf 107763280150566) (lf 1859763) (lf 1859763))) (node (node (lf 6420178585566483398790) (lf 1135006070465789957) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3557187619) (lf 7822230230848925761582) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 15235268670) (lf 119311441748167) (lf 119311441748167)) (lf 140204310257855)) (node (node (lf 3825410071) (lf 927828389891653660) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 112156629106742) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 999890386271125518) (lf 1892579) (lf 1892579)) (lf 3424565)) (node (node (lf 11208532131) (lf 116554675683356) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 9371972923417646891086) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 10738679834) (lf 8389501029) (lf 8389501029)) (lf 3408231))) (node (node (node (lf 1253509) (lf 1144001175831429150) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 7600842279266732589100) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 124807321747518) (lf 14027448525) (lf 14027448525)) (node (lf 16980549813) (lf 14765391920) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 139647037456438) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 9371864819434403758126) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 14496325720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681)) (node (node (lf 2080612379) (lf 1026915279751708700) (lf 2080612379) (lf 2080612379)) (node (lf 175926021652528) (lf 1135023662652096566) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003056068993060733092) (lf 14899331086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 1144040757645852700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647243) (lf 1144031961552781398) (lf 647243) (lf 647243)) (node (lf 1957999) (lf 122057603153968) (lf 1957999) (lf 1957999)) (lf 3539315))) (node (node (node (lf 11476770955) (lf 1035922481355735084) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 1035922479140749356) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 15235055652) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 13960183888) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 116557293027412) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 9372080992216517935150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 936836692819181580) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 1288063580369010702) (lf 918833285130780700) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926090784102505085681668) (lf 7822347340931912024140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 122060555845652) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 3825541159) (lf 9371729702649489375262) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 792710506875322380) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 972891879459455056) (lf 16040714415) (lf 16040714415)) (lf 3473791))))) (node (node (node (node (node (lf 548875) (lf 94560953008133) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 7896017198347805163550) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 1022431474018287628) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709681) (lf 1802400) (lf 15906709681) (lf 15906709681))) (node (node (lf 11476885643) (lf 1144008871808172039) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 7896125292435443646508) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 1022425978204897318) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443580601) (lf 1818812) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 1144030862645379156) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 1026919677798301748) (lf 3825655861) (lf 3825655861)) (node (lf 23220338714) (lf 990883186882166796) (lf 23220338714) (lf 23220338714)) (lf 3227927)) (node (node (lf 122606352326811) (lf 1026919677798285340) (lf 122606352326811) (lf 122606352326811)) (node (lf 117111747322053) (lf 954875277631717452) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908967) (lf 747685509140365334) (lf 1908967) (lf 1908967)) (lf 3490133))) (node (node (node (lf 1597603) (lf 117656804573212) (lf 1597603) (lf 1597603)) (node (lf 3154468875) (lf 918821191845249054) (lf 3154468875) (lf 3154468875)) (node (lf 61028331806735) (lf 1022431474555158548) (lf 61028331806735) (lf 61028331806735)) (node (lf 811091) (lf 14899511332) (lf 811091) (lf 811091))) (node (node (lf 81605370651179753903570950) (lf 1144009971319816199) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288703017) (lf 1026915279752134700) (lf 3288703017) (lf 3288703017)) (node (lf 8117540287063797563540) (lf 124809469427768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104127525053) (lf 14765654096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84023517546404981246148614) (lf 1135033558861054054) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819194011) (lf 8486466143189543338036) (lf 12819194011) (lf 12819194011)) (node (lf 139652943691934) (lf 828750301896310798) (lf 139652943691934) (lf 139652943691934)) (lf 3440941)) (node (node (lf 8191210140627843104918) (lf 1035940071326973980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 9298113889528636407886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 14899396630) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 1368199) (lf 810734803405406238) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 9371900839435329765406) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131406606491791) (lf 1022421579353014298) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566549) (lf 101166881374256) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 112159112134710) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 954858784151748654) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 124809469542470) (lf 135804250415303) (lf 135804250415303)) (lf 1148553160883421374)) (node (node (lf 10268893333) (lf 1035914782559158300) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 954876376337989686) (lf 8523341871) (lf 8523341871)) (node (lf 64328208785445) (lf 101164599672846) (lf 64328208785445) (lf 64328208785445)) (lf 3424567)) (node (node (lf 8338730055520019054755) (lf 1026938369496236060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 9371909876321398472788) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 14899429402) (lf 7315497005) (lf 7315497005)) (lf 3309929))) (node (node (node (lf 1646737) (lf 918828891043889196) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 9371729710346070769708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 15235530912) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 107764488110136) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1026932874152804428) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 7896161322331974303790) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 15571116136) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 86871821664394) (lf 95661135872028) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 1135024762163740726) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 792721505279934484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591)) (node (node (lf 88858040197222780681601030) (lf 7600833264370896437278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 1135032458745249888) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 14765490336) (lf 8523735087) (lf 8523735087)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 95666571690012) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 918821190502891550) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1022418280012775438) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723297968) (lf 91270471270436) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 42334217805837) (lf 95666571755566) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 927836087681400876) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510599237843) (lf 1044959919260631078) (lf 121510599237843) (lf 121510599237843)) (node (lf 135256306679992) (lf 107764890763326) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 83418980840616371656237060) (lf 1135024762768031830) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511025036863824265240) (lf 7896125296833490157620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553297895628) (lf 990896381021896716) (lf 138553297895628) (lf 138553297895628)) (lf 3277083)) (node (node (lf 105014166282383) (lf 112155286749212) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 9371900864724097204300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908937) (lf 891800697216483350) (lf 1908937) (lf 1908937)) (lf 3490135))) (node (node (node (lf 303109) (lf 125353251864604) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 9371864810638310735902) (lf 11611234443) (lf 11611234443)) (node (lf 12322920480632667160590) (lf 124805308399638) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007267) (lf 7231952430489609371686) (lf 2007267) (lf 2007267))) (node (node (lf 96216999387275) (lf 927840488210939956) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702697) (lf 8486529189186280128556) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834291348) (lf 124807724630084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1139544861982818492) (lf 15571075176) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 711652314142883974) (lf 1144052852743716988) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103366039781530) (lf 1144013269855109172) (lf 103366039781530) (lf 103366039781530)) (node (lf 23623114832) (lf 120957017636878) (lf 23623114832) (lf 23623114832)) (lf 3408175)) (node (node (lf 88521290481808) (lf 963883575726948380) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 8486466157483194499150) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 828750302701617178) (lf 1958091) (lf 1958091)) (lf 3490145))) (node (node (node (lf 79791760605869320014184452) (lf 86870479077406) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1035914782559698974) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 124809469181978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852433461) (lf 999903582692556848) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288473613) (lf 117656670355510) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1035923578652377134) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 124809335406672) (lf 118211661586583) (lf 118211661586583)) (lf 3449251)) (node (node (lf 10805780629) (lf 810742494416699420) (lf 10805780629) (lf 10805780629)) (node (lf 69823216607263) (lf 1035941170838618166) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 999903580410855438) (lf 130307766132933) (lf 130307766132933)) (lf 3350935)) (node (node (lf 99517413499043) (lf 125351037239324) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 1144030862041153620) (lf 15638012101) (lf 15638012101)) (node (lf 1941677) (lf 122056797847588) (lf 1941677) (lf 1941677)) (lf 3539307))) (node (node (node (lf 7379454317793767374980) (lf 963864887183458348) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 9371756731943835041836) (lf 34637904994319) (lf 34637904994319)) (node (lf 696403) (lf 1022418281489170468) (lf 696403) (lf 696403)) (node (lf 7986798647) (lf 14765457464) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 954876379760590926) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 963865984212058158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 990874390789013516) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 156132597465100) (lf 963865983540641820) (lf 156132597465100) (lf 156132597465100)) (node (lf 14161584323) (lf 139646433230902) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 122056529313812) (lf 135805324288167) (lf 135805324288167)) (lf 3375437)) (node (node (lf 8486285992611741450374) (lf 8412490003615593103390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1144052852273938528) (lf 1679437) (lf 1679437)) (node (lf 1958095) (lf 122058542678078) (lf 1958095) (lf 1958095)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 98965106622492) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 86867861487646) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 15234875406) (lf 130306960629901) (lf 130306960629901)) (node (lf 129757943038128) (lf 7231952429390097743908) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 112711552835723) (lf 963865986695086126) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 7896161321232462676012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 1022425978875985968) (lf 121510599237829) (lf 121510599237829)) (node (lf 134155989614776) (lf 14899724350) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 954846693886673028) (lf 138547391594592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341491) (lf 7822347327737772490804) (lf 12819341491) (lf 12819341491)) (node (lf 138553297895628) (lf 14765096972) (lf 138553297895628) (lf 138553297895628)) (lf 3408159)) (node (node (lf 122606218076311) (lf 125351036895260) (lf 122606218076311) (lf 122606218076311)) (node (lf 56630687948871) (lf 9298122895628379537484) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 10738647062) (lf 893003) (lf 893003)) (lf 3277145))) (node (node (node (lf 1351813) (lf 138547525812252) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 8412643126002923978782) (lf 1400995) (lf 1400995)) (node (lf 122609573945543) (lf 1022421579084578838) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023635) (lf 999903582021468198) (lf 2023635) (lf 2023635))) (node (node (lf 113810124955787) (lf 1026919680013271092) (lf 113810124955787) (lf 113810124955787)) (node (lf 797232803100295312) (lf 9372080991117006307372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419557713788950) (lf 127558584074344) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 210015244697662)) (node (node (lf 963857191810515078) (lf 810734797835190300) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 927853678659469366) (lf 16980091053) (lf 16980091053)) (node (lf 843875) (lf 90169483231246) (lf 843875) (lf 843875)) (lf 3309873)) (node (node (lf 88521290481808) (lf 1135020364117164060) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028807) (lf 1035941170838765646) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 120957017735194) (lf 1663147) (lf 1663147)) (lf 3457381))) (node (node (node (lf 1384583) (lf 1134993976442454046) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 9371972897029367824414) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 124806382223408) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007221) (lf 114361021104176) (lf 2007221) (lf 2007221))) (node (node (lf 10805715087) (lf 138547391594550) (lf 10805715087) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 7822338317239982850094) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804116066455) (lf 124809335472216) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 14563942553) (lf 954857684640038940) (lf 14563942553) (lf 14563942553)) (node (lf 140200551768223) (lf 116554675683382) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229124) (lf 118756785979406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473729)) (node (node (lf 125906229502117) (lf 1135032458745249820) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1026938369496318038) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 120957420437542) (lf 16980484301) (lf 16980484301)) (lf 3391859))) (node (node (node (lf 1812062219) (lf 1026915279751708679) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 963864884029079596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 1022435873675477028) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 12752224318) (lf 2023639) (lf 2023639))) (node (node (lf 14161191059) (lf 1135020364721520718) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1135002771931267118) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764553) (lf 792721504743063564) (lf 119311441764553) (lf 119311441764553)) (lf 3326223)) (node (node (lf 34636696870927) (lf 1135002771930857500) (lf 34636696870927) (lf 34636696870927)) (node (lf 8338874188302428700867) (lf 1135033558256894006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 96766955749396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457359)) (node (node (lf 1384489) (lf 7822203200455068467230) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1022401787203895308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 936857584882286662) (lf 16040911023) (lf 16040911023)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 112159246352412) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1144001175226859550) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 103364025933844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 12617809956) (lf 958515) (lf 958515))) (node (node (lf 918828891648401540) (lf 1135002772535476270) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 963864884700430380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 15235153968) (lf 134704738771093) (lf 134704738771093)) (node (lf 25502392436) (lf 122060556255302) (lf 25502392436) (lf 25502392436))) (node (node (lf 1237015) (lf 1035953267547095140) (lf 1237015) (lf 1237015)) (node (lf 12685041819) (lf 7896161325630509187124) (lf 12685041819) (lf 12685041819)) (node (lf 140202699514015) (lf 720658413281001486) (lf 140202699514015) (lf 140202699514015)) (lf 3260711)) (node (node (lf 122608365592727) (lf 954875276826345500) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821735768226848774) (lf 9371972922318135263308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 12617695254) (lf 811083) (lf 811083)) (lf 3440987))) (node (node (node (lf 319495) (lf 139647037456412) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 954849988864278558) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439695047) (lf 124805308432410) (lf 122609439695047) (lf 122609439695047)) (node (lf 1728691) (lf 122060555993126) (lf 1728691) (lf 1728691))) (node (node (lf 7600770206283894702214) (lf 1135006071070359604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557187603) (lf 7896017207143898185774) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 15235317828) (lf 119311441748119) (lf 119311441748119)) (lf 140203773386943)) (node (node (lf 5972893719) (lf 954849988058529820) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 1026932871938015286) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 91268994875406) (lf 1859779) (lf 1859779)) (lf 3473717)) (node (node (lf 11476967587) (lf 1035944469373550620) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 9371981930616901648462) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 96767358402586) (lf 7315693645) (lf 7315693645)) (lf 3424615))) (node (node (node (lf 1384581) (lf 783720902088310828) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 783720899605282860) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858316945) (lf 124807858618438) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547861) (lf 14899609648) (lf 16443547861) (lf 16443547861))) (node (node (lf 11879456909) (lf 954875280114745420) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 927837187193028654) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 15235481688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449)) (node (node (lf 1946378259) (lf 1035922479140667420) (lf 1946378259) (lf 1946378259)) (node (lf 175926021652528) (lf 1144030862041055286) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074083391570215076) (lf 127552879132686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 1144052852273938460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9298185951520720978006) (lf 614467) (lf 614467)) (node (lf 8523735143) (lf 11812470832) (lf 8523735143) (lf 8523735143)) (lf 3252619))) (node (node (node (lf 13624254603) (lf 1135001673023848492) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 1135001672419295276) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134419) (lf 1022413883576811558) (lf 14430134419) (lf 14430134419)) (node (lf 16577798361) (lf 120960776110168) (lf 16577798361) (lf 16577798361))) (node (node (lf 12013756563) (lf 1026937272199315540) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 918833285130797108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 120957017620492) (lf 14564368585) (lf 14564368585)) (lf 3277077)) (node (node (lf 1288063580368977934) (lf 927840484519739420) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681115941660810297348) (lf 927853679867445324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 14765162516) (lf 57731273498665) (lf 57731273498665)) (lf 3260753)) (node (node (lf 7046766631) (lf 810734797969588254) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 1022413881831981068) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 13959954512) (lf 16040927441) (lf 16040927441)) (lf 3506559))))) (node (node (node (node (node (lf 286739) (lf 94566925828124) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 810734800788160542) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1022435872064864268) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 1818784) (lf 15906513073) (lf 15906513073))) (node (node (lf 13624369291) (lf 1144008872412823596) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 918828888426643500) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486623812) (lf 1022431475763118118) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443449529) (lf 15570796648) (lf 16443449529) (lf 16443449529))) (node (node (lf 83417800140907063963435012) (lf 117656670437462) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 1135006070465806388) (lf 31339772813353) (lf 31339772813353)) (node (lf 23220273178) (lf 96766418878476) (lf 23220273178) (lf 23220273178)) (lf 3277079)) (node (node (lf 88521357582479) (lf 1035926877187244060) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377247941) (lf 8412670172889455689804) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 828750302433181718) (lf 15638257865) (lf 15638257865)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 6442680325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 8412634118803669221406) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758551622) (lf 124809469132820) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 990888686185218086) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 1144009971924451374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 1035922479141093420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 12348842040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104597410012) (lf 122060556402776) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 118207768879251) (lf 1135033558995271782) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466222563498) (lf 9298122882434240004148) (lf 104466222563498) (lf 104466222563498)) (node (lf 1144036915261587614) (lf 855771899660582926) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3457325)) (node (node (lf 8191210140627843104910) (lf 1135019264605519900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466154191170060422) (lf 9371900865823608832078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 738678310154043418) (lf 1941707) (lf 1941707)) (lf 3375457))) (node (node (node (lf 1630343) (lf 86870344515614) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 963857188119035934) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1022425977399590938) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566517) (lf 120958896963632) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 113258623778870) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 963865983540707374) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1044959921408114758) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 10805780631) (lf 1134993975837704220) (lf 10805780631) (lf 10805780631)) (node (lf 8523341855) (lf 963883575726948406) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280644) (lf 120958896685070) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473719)) (node (node (lf 1351717) (lf 1035945568885194780) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1026937269984690260) (lf 15638012103) (lf 15638012103)) (node (lf 1941733) (lf 103365100175396) (lf 1941733) (lf 1941733)) (lf 3359083))) (node (node (node (lf 1384601) (lf 927836090164428844) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 127558583844968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 108863999754296) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 1135019265209892940) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 954858784957300782) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 720654015100207116) (lf 53332287348809) (lf 53332287348809)) (lf 3260685)) (node (node (lf 15944730714125) (lf 918829986595848220) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1144031961552699446) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 103364831641620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227975)) (node (node (lf 88859811120685952419553286) (lf 7822194193255813709854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198019) (lf 1144039658134208608) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 14899708064) (lf 7449731119) (lf 7449731119)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 98959536390149) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 927828389891850270) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 1022421578547707918) (lf 130306960629957) (lf 130306960629957)) (node (lf 1071986469257216176) (lf 846773497975144484) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 80999653353768227677749252) (lf 918829990421299246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 8412643133699505373228) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530437) (lf 15235072038) (lf 119311307530437) (lf 119311307530437)) (node (lf 135256306548920) (lf 118760007204926) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 117110136283283) (lf 1135024762902249558) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 918833286473154612) (lf 12416622761) (lf 12416622761)) (node (lf 14832795852) (lf 104463000387596) (lf 14832795852) (lf 14832795852)) (lf 3375389)) (node (node (lf 122606352326799) (lf 113254932594716) (lf 122606352326799) (lf 122606352326799)) (node (lf 8412670172895966150788) (lf 963882476886474828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908905) (lf 120957017702422) (lf 1908905) (lf 1908905)) (lf 3178841))) (node (node (node (lf 565253) (lf 126450682527751) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 7822347315643144585246) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 1022413882503069718) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007251) (lf 8560118003799113007142) (lf 2007251) (lf 2007251))) (node (node (lf 96217938927759) (lf 954862085975212084) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 9298185928430976794668) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 124807858847814) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 1144052852877934716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465551409306) (lf 9371972909123995729972) (lf 104465551409306) (lf 104465551409306)) (node (lf 193520556769360) (lf 122056529264654) (lf 193520556769360) (lf 193520556769360)) (lf 3440943)) (node (node (lf 88521290481808) (lf 113256140750876) (lf 88521290481808) (lf 88521290481808)) (node (lf 4899528773) (lf 9298122896727891165262) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 103364831690778) (lf 1958059) (lf 1958059)) (lf 3514795))) (node (node (node (lf 1106053) (lf 1026907585519583262) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 1134993975838244894) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 1044959918455324698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072821) (lf 104465416306736) (lf 2072821) (lf 2072821))) (node (node (lf 5435957261) (lf 125353251864630) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 1135002771930923054) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 124809469624400) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 12416393365) (lf 94561624227868) (lf 12416393365) (lf 12416393365)) (node (lf 12819226783) (lf 1135020364117164086) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 104463134605326) (lf 130307766132901) (lf 130307766132901)) (lf 3375425)) (node (node (lf 125905692565667) (lf 126450683084828) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 9371972926716181774420) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 11007164452) (lf 16980484325) (lf 16980484325)) (lf 3285391))) (node (node (node (lf 1138699) (lf 963864887317676076) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 918828887084285996) (lf 34637770711055) (lf 34637770711055)) (node (lf 712787) (lf 124807187562532) (lf 712787) (lf 712787)) (node (lf 7986667575) (lf 14899675192) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 963883579015348302) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9298122879135705120814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 720660612170072076) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244303)) (node (node (lf 1302559) (lf 95663954444316) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1035953265466703926) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 10738630676) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 1035920284480454790) (lf 8486276979910565527582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 9371981942711529554020) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 12751994942) (lf 1958063) (lf 1958063)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 8925921308) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 1026907583170396190) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1022401787740766228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 7305739405685070168100) (lf 974965) (lf 974965))) (node (node (lf 774698310208405636) (lf 1026916381478387758) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 954857685445673004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237781) (lf 1022431476434206768) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072701) (lf 127556100358206) (lf 2072701) (lf 2072701))) (node (node (lf 7822230218758660702340) (lf 138547525812320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341483) (lf 7896134304032744914996) (lf 12819341483) (lf 12819341483)) (node (lf 140202699579599) (lf 14899314700) (lf 140202699579599) (lf 140202699579599)) (lf 3490079)) (node (node (lf 105014032031887) (lf 126450682740764) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 9371909871923351961676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 96767089967126) (lf 909411) (lf 909411)) (lf 3342681))) (node (node (node (lf 1613957) (lf 139646432673797) (lf 1613957) (lf 1613957)) (node (lf 1400971) (lf 8486430102297896402974) (lf 1400971) (lf 1400971)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023603) (lf 104464745218086) (lf 2023603) (lf 2023603))) (node (node (lf 113811198697611) (lf 1026919677798285319) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 7527082325669036064814) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1859772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 210015244632126)) (node (node (lf 1253401) (lf 86865042718748) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 954875276826345526) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 846767998940528654) (lf 811043) (lf 811043)) (lf 3375413)) (node (node (lf 10805772432) (lf 1144027563506122780) (lf 10805772432) (lf 10805772432)) (node (lf 5436416069) (lf 1135020364117311566) (lf 5436416069) (lf 5436416069)) (node (lf 1071986468854513834) (lf 122056529362970) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3506533))) (node (node (node (lf 1646727) (lf 1134993976576671774) (lf 1646727) (lf 1646727)) (node (lf 130304812916909) (lf 9298194927933650157598) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 124806919094328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 118759067680816) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456911) (lf 138547525812278) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 7896125293534955274286) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 124809469689944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529)) (node (node (lf 14564139161) (lf 963864884028997660) (lf 14564139161) (lf 14564139161)) (node (lf 139650795946142) (lf 1026937269984591926) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229092) (lf 122060555796494) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506497)) (node (node (lf 6641602578041397330052) (lf 1144039658134208540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 1035945568885276758) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 11141382182) (lf 16980484269) (lf 16980484269)) (lf 3424627))) (node (node (node (lf 9597722763) (lf 1026915282100977708) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 94564442882092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916739) (lf 124809469263908) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 13154877508) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 1144027563976278094) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1144009971320225838) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 103364831576076) (lf 14564384981) (lf 14564384981)) (lf 3178773)) (node (node (lf 34636696838159) (lf 1144009971319816220) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 1144040757645852726) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 120958896734228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490127)) (node (node (lf 2751782949) (lf 783713203023888414) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 124805308317708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 972886381901316166) (lf 17114718415) (lf 17114718415)) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 113258757996572) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7600977379558972555294) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 124807187431444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 104464611000356) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 1135002772669693998) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 103366441852984) (lf 121510330671253) (lf 121510330671253)) (node (lf 25502392428) (lf 14765572166) (lf 25502392428) (lf 25502392428))) (node (node (lf 47832447049751) (lf 1135032459349426276) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684976283) (lf 954862083492184116) (lf 12684976283) (lf 12684976283)) (node (lf 139652943757518) (lf 82472901722126) (lf 139652943757518) (lf 139652943757518)) (lf 3309863)) (node (node (lf 122608365592719) (lf 963882476215304220) (lf 122608365592719) (lf 122608365592719)) (node (lf 118211393151171) (lf 9371981929517390020684) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 7231979443291280621590) (lf 614443) (lf 614443)) (lf 3473755))) (node (node (node (lf 581639) (lf 774706006252159006) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 8412670147600688250910) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 1022407285701640218) (lf 122609439694991) (lf 122609439694991)) (node (lf 1108019663920054450) (lf 14765309990) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842263877932630150) (lf 1135006070465789959) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691405347) (lf 9371756733043346669614) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 1022431477910601798) (lf 122610110881991) (lf 122610110881991)) (lf 140204243271902)) (node (node (lf 3825410069) (lf 963857187447488540) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 1035940071326974006) (lf 4228309023) (lf 4228309023)) (node (lf 1859747) (lf 990888684574605326) (lf 1859747) (lf 1859747)) (lf 3522869)) (node (node (lf 12013838499) (lf 1135023662652096540) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 9372081009808703979598) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 120958896783386) (lf 7315693613) (lf 7315693613)) (lf 3457383))) (node (node (node (lf 1646725) (lf 810742499852582956) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 8412499018511429255212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 124808529707088) (lf 14027448521) (lf 14027448521)) (node (lf 16443547829) (lf 127555160834096) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940557) (lf 963882479369502796) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 8486430111093989425198) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 15235530972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217)) (node (node (lf 10404098780955983101962) (lf 1135001672419213340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 21475344440) (lf 117654187327542) (lf 21475344440) (lf 21475344440)) (node (lf 1892455) (lf 720658413683654676) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 8412526040113757855876) (lf 6641602572536254922782) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 614411) (lf 9371972927815693402198) (lf 614411) (lf 614411)) (node (lf 7449927759) (lf 120958628397112) (lf 7449927759) (lf 7449927759)) (lf 3449251))) (node (node (node (lf 10403045515) (lf 1135001673158066220) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 1144008871808253996) (lf 97318524510351) (lf 97318524510351)) (node (lf 963886882651390098) (lf 1022418281623388198) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577798329) (lf 14497054808) (lf 16577798329) (lf 16577798329))) (node (node (lf 14161240211) (lf 1026937269984591879) (lf 14161240211) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 927840484519755828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368537) (lf 10738565132) (lf 14564368537) (lf 14564368537)) (lf 3326229)) (node (node (lf 88521357615255) (lf 954862082686615580) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111747289283) (lf 8486430127586663841868) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282128667113555558440) (lf 14899380244) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375445)) (node (node (lf 3288670245) (lf 7527082316872943042590) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849541) (lf 1022418279878557708) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040927409) (lf 14496825432) (lf 16040927409) (lf 16040927409)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p29539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc2ba8393084e1ddc3d787fd0d6e40e61a088d4a06f178c81a8fd70d6e1ac449283450cc614ec2c285e90aee2274306827b0b6d40d63f987f50f4e14b2819c4f709ad40c63e887b4a05f17747cd502d8c8616ec29983792052151a375c0390fc21bac052502b8bba158a36cc7dd0db2013222cc4592003400402650298d36409e3d987df0fd540960a4806ca0470a040f65021a02223bc347501f8f1e1c063f08700a01f3f9c3cf48ef82a6403a3eac7e90faa18a239ac4b111dd1be63f186f88de71cd43d286f2a03b03a4091501b85fa1fe43a2c7df0e89406632590178fbe1f5c31447398fd21ce23c9c7dd0f2540563f086eaa02719942ee84dd07261ae47ac85629eab19ac2598f550ac51b8e3f186e2a0230554807c0e100d94036071806ca017054c804c0e3036d401e79f84a6a003400436c500581c2400e0a981b6a0031f743bd4fff80820a727fec921124601b27fdc15700d93fe61558f038bde0a62256cebd0c8a3c0a252c4a50c5e12b27fbc37106d2128a7fac5c30d3d3e1616582c91ee117e62fc8f849fe719dc2f886c09fe314b4779cef30f313fbe07081b48f131f7c3c44fed8f5e1dda7f5c157043203940364fe98e8e3f9e3e887be9fcb0e842ba4fe38f5214aa7f0c46f0a053f7e0c281b09fbb1aa431883269fb706c46344fd98fd21ea23b9c7e50fea1dca7abc5351ead3f5e33285dd0d613f5606b80bc9fa70a7c1b04fd1872a158a7b5c7ad1ed53f3e3fa874e9f9b116c225470b8fc21c2a36dc6db00993f2e3fb86b08e971e943a54fc988de12d27e3c5cb0c153f1636986b09f8717bc3084fc18f9616827dfc5eb0d7d3ef62f782949f77023468b4fb98cf21afa3cdc6670d691b2e36587e68da71fcc3fb86d30d961f943cd8f539ea6165434f4f6387b217047b14f098c863c227dbc2310b6d3ed63d687ef0f423daa7d9c0b908993c1e3d68f6b0f321ac436986171e0d3ec63fa87989ed7141c28285991ed53ebe0328fad80d206ba7d5c5e30d6d3ea60d88e068d8717ac3614fa78b860a8c34f8fa586c23e8e3f387e90ea13c1633486b48f5b1fcc3fb86d30d961f943cd8f048d9f1b3c3d64fa181ee04d27cfc3411d293e7627284b49f37170c7c386b09f3311dc23c80268d8b0d4c3624f9784360ad226fc5cd0671136626f863509b13e562f2866906921aca7c9c5ed0b6d3e461f483e7004d1a6634c87331f1f19942ee86b28acf14d42b34f8d8a7617cc1d0867b0af13e2e1f08f649f131704351c6450d453e1e399869e9f0b0d443604f838422082c2ab4f818a7614fc0f647c78da61f1c2d047c98b4209cc3e487e90e593dfe2d087e50fea1f1a3d0c6cf0f413df62e08f7b9eee1a647bcc7e50da61e643f98ede9eef0f6c2f186170c361ac47bacef10a053dce3f4879a9ee30f941f180269edf1ac4778cef10f353db6043837301fe009a7accf590ff13dae31086b09ed314f429f80269ecf199c35847718fa21dc27b2c5d91e593d8e3fb86cb0f361fcc36987e50d32186c2814f618a72195c2e785569ebf02e4118834f05313d7611882989e9b14e42e98f2c8e673d343f946d18da21cca7a5c2211e953d6e3978f598fbe1ef275fcebf0b413d5e1ca85669eab1efc3e8878a9e970d1415186b91e9609ca7a9c5030c361a727a8c46b09650fd628183f50edb1e643fa876c9e9f1e647a6c7f50fc91cc63e887309e971cc43e887fa9e9307ac2fa81ee8db71f3c36d456b86d20e92142c0450ad60a140f64f47806a082c0dd81da9e8b03840db40978062095404b4f4381ea03cc31f4f4185860c9a6fdc0330ca6195408d4df78972130431f4df59bea37dc1d88dfa9beb0ecc1dd8df49e7f00cc0a7806c9e7b15bc1e38f229e7706ec0ec4f398caa0baa79bc04706de0f841d14f358a7214f41c54f33887a0dbc1d14f319e5e3cc41d483a7086a0da420b4f3187820f0c20b4f2f887a0eaa796c22b0b6d3cae2f98f2987c216da791c0451e453c9e07881129e4b03c40a781129e4707bc01283a69e43133c264863e9e3f011c1e3806c9e3b0c4c78dc65505dd3c6616f83129e2f03c417181129e2b176412f4f138062025a786c0451e193c3e1058f0e9e23054c0da4f0f808a06ec0f74f0b85023c2a786c1ef002201b2785c045041a07c2784c6d31e0f1f943504f058a0a141c30d8f038b2a1a82780c0a102f51b360e586cc9dff173c32b86a89dfb19a41a586b88edf0f4403646cd86f2192404685330a961ecc36687250ede3bee765859f07ed3be603085009def17ec2284ef59db214a2779c7f50f4d3bc636587f69ddf0e7c0134eed88aa14b2775c2a306c13b2e2e28eca9d9314cc32585bf1d913ba6182835e9dcf0b0c1774ee589ca14a2771c5390aa93b8638287dd0ddd3b7e2f183db0d6218842814edd8ffe0d843acc6d10eb13b6e1e5868a9db33acc3d34ed7823e05e276ac1d51da714e41c3855c9da3191c767c5c30d353b3635a86b70c2e164434d4ecb811a0912764c1cb0a953b1e3cc879b0da61b2c3f287f70d3216443584ec58d6a1fdc365879b07b2171476186250a053b0e2f282210d663b062d087f71d7f1fa43e44ebd88da140a75dc36907821944329838c9d730a8c2f283451d6f0d743598eb58e9e3ace3fa87f29d63196435641b3811a05aa0d8c1b100c206ca1d5c36f07553abe1eb8395084d) (ReplayFast.packedGroup 6 0x1fcc3fd87f50fa21d3c3df8e0d0caa0b0c1768e9786060d7a706c8b51152078c7064dd3806600d432a8ee69ba3013c02e801103d636bc02d80591ba2374c395c033006a236445188c112520cf432a82c30bc2078c17782ed06620c0c4418221054609cc1ad8fcf0e553746027805d002207ac6d78dd10ce2360c01980351d2e222432a82c305de0c64717880a9d2f013c02e801103d636bc02c8033006a36ac81f865505860bbc19882b51d2e21e41518ddca07f22e474bc1e31bad36ae02c8033006200d402e88a90caa0b0c177833106320ad44308817054635966d58d6502ce33d26e8c04f00ba00440f58059006600d446c88a3118224a432a82c303c60bbc19882b511060a8c6e84cf7843e00dc761804f002201740f58daf19ee3a2e3238e8b0c8e0d142f28e2d0cd20c143598e8d9d6a0d7a745c897111622642dd8e8986821a62738c3051bc538b646788d10b761a6267bc04f00ba00440f58daf006e3b0c02d805919ee37246e9c6711f7e360c0c881b49b93016c166805d0626013c00881eb11b2228c4908dad92520cf415c83050a66178433681e31c5a0bec2bd87490aca1d6c3e14cf7809e017400881eb1b5e016c1668313006e3b0c02c800f001a349415a8cf70ce217ac6c1860d06a615ec05d816510a2361e44b888b0f6a217267bccf712413496027805d002207ac02d80590062003c0068035045609946e986711b060d4c18c812d017621444458843060a3492428c00f00b6013c0968e71060a37244288d259b0e34940b88dac9ce3205c717c0330062369a67fcd6f02ce33fa6e9c04f00ba00440f588d9114624a46e4c30503c6374a6d7c5850ce6386a124c2490b6d369e6b78cff02ce36ea6cfc5850bd2183267bc05900ba0ad401a88a311060a8c0e58e12924b11bc28247bd9d2e150c74647758fa21dd22a2ccf702ce36ba294c7f10eb20d7225dc4bb0c7d087e2a286330b5618ec31685290b0a24942bd80371d86247c299805b00b200cc01a805d00be087c3d9887d11aa3c343de87b5117a0bb43448da71b3e316a6d3c8d50c6618e402d800f009e1f5c2fc834f125a21540968c2d2026047c48647b583961ed2397c1cb0e5d367e02c8033006a08c4161829d05da0cbc0c08f108a8b15146c5c05b19e301640db47d780b601641a781ac8f973fa481b4545806e3b0c48f821f0f6621f42f785290af6151446a87cb0f6a22f43eb8033006a0b0c176867f0f7a37223ebc0371d86247c294857b043e1ecc43e854511aa1ed445e87cb006600c401a82c305de0c644198cf11ac2059c6d347b58b7e14cc32582b9060a152416887b50fa21cf23e5c5bf0a66190432a8549117a1ed415c83050fa21cf4168475586720c9a2a2c21f0bde14a42c2805b00b2017402f8f0d0a8a18443aa823105291ae63ad87ff0d711d5602c800d009e08c41a782970b6e10cc05e45458a52161401b8ec3123e087c3d9887d039622f432a85ef006600d42a282c305d9151602d805f039622f432a88d5124a15ec019800f009e004c01b83030d1219fc3de87550c92151448084a908ea24341d381310f960d3c42a811f1b151f2e7458e890962367a3dec33b06821b044964755839622f42df85331bde0a7c46a805b001e013c13e834f0b6e04b41ea866d00620b0c2fc863f125a11a42ee835b0eaa1d4c3e887df0f7e1f2c3eb85650b4218a411d82f719d51ece01880350556089c130472f8c9614cc2df82a30442152412087b30fbe1c9210fc5290b0a249444e85e10af600dc761891f0a6638bc46a866d03c615943de87bf0fbe1f443978747206e22f410f8e7110fa40f6151903c843f227402c8031006a017414f82b504e6087c1988264a06f0ae418282fa9eab16bc3084e2f868a38bc338892c9ce300c401a822b04c139960e58c6e8a5314a401a8c7b0a5200dc761891f1c7732f42a18ce4991b07dc6464e3984fe0a1c1974e2f86760d144968d838bd61b02294c8d50a5200dc7618d83123d38b601a80371c1238bc2a18e2c9c3717a42bb4d838caa22f402d8035006e017418283131ce2386c2a18e648eef146c7df4529806e3b0c48f805b00b2003c027805d0a5224b43388fbf0bd61a2c34686c109c61ddc42a81b511aa0c4c0968d83023e2434705c2c31bed360e01a80371b26362c2a18d828eef14cc0278011002600d401b805d00be146c28e8355121a23d41d1889d03d6235423785e70aea24941ca81e31eaa382c2a18e388a531ddc47a85ed0c16114c48a90370c6a198c3398675124a24342ee86b10fe61fd43d385291dca2402294c033006e12a427185289c1b14cc01a80371c1a15942a18e3aa07b08841395037806e3b0c48f877711ea17b4305845308b61a2c81b890d09c6239c48a83d908de140c81cc7990fea1e9c294503791ce16f427b890106f20f6475e876d07e51dde21090370bde1ddc30550378bc6108444e88d50cd20d2435c87f30fea1d3c44e83490eee3f4c30a477780b2017c3bb84669d8714e481c4777922a116c47a85e30d5e114c01b903707aa16d42d685b10eee24947eb87f30ff61fd43e8874f0eea10ac04f903d1d86247c81cc6510b121552761c9250cca00c401a8533207222741a28fd304c221f42df8ec2a0730d3c01a80370532182481c8e971d1a150c70f503d80b601640da903b8a4a381a3bbc5e30b0a)) (q (ReplayFast.packedGroup 6 0x1c5e3d787168e231ebc38847818fa23f0239dc7df0e751d8e3ef87808e9b1d343b147978e9a1e5a3b5c74d0ed51e963d287c48e3f1e9438f475d8fc61d72363c7e10d8d18a63ed86288dbf1f6431446dd8fa618a22d0c7cd0b41013636f804c8daf1b7402646d58dae0132364c6d50099002e364800aa0b30de42de864907ee022c13281c70a95152629985488a9714cc2a546cd8b8a1b321b7c04706dd411602090449c77173471d4fd580823f5270dc53b1c35343e22d8d0e8fcf172c3f34ff9844e3fe2142c20d05093d260228f48812f037404b4f838a723e0a2b5c0470ad53d7e2fd8f5e9f43010c7d050578bc63d9a797c0471e5d3cce0238f329e77082c79d4f2580663c9279ec2111e793c9e0198f2683d701140f541ed808a07b20f7c04503dd07ce02281f2874f011c1d343a5808e0e921d1c04707450ea602383a88757011c1d541f1808a07c20ecc03503b1026e018809a813300c404c41c58a7e07121bac53d06e904660198118822b00cc08a41138066044a05fc041017d030e02080c28af314ec2bc412f808604ba098c043026104d602181348267010c09940c18082030205dc041017502f602080bc813b00c404e41178066045a096c0430259046e019811a8aaf14e42ab455b8a72156a2bbc53b0aed15d629d857483af00d40eb41df806a077a0edc03503b5077601a81dc871700dc1c54389806e0e221c7c037071d0e3601b838c872300dc1c845598a7215622aec5390ab9412602090489d87171c76147b38b9a1eca7c0c0451f013cd601b8f349d7700dc75d46c78d8e002a22cc0d10762116282ac0bb0102020c2db4d5f874e14f41b8863e99d733ac6af81671b01414e31f81011c2d41462d98237046a18fc827c47b08fa009a70bc5b30b6202247b44e09860a1ed40e58e170ac23822826c43108cd412e2ee8564a09303642199044885f089c06c80df052e3c3c130436f885e0dbc1d250478c5a18cc3455045810602f2821c041008a0a5a7f2c5390aae1a3410a8d189fb319442c4868a9fa316fc0e582409e1b19d42f6853b0b0a3f92745c53f0b66076c1304e898ca613fc3474e3b85661efa71bcd4f04d638da35cc6690bca0d140f190370d721d222aac6511db61552717c67509b618bc3474df18cea194c27b868e8d2b37c42a18dca8d271a4c31586949c3f05540db4dc9829605243474daf89f6137268cc68b0d1a055c1894d0f8bda0f842264cf79a42339c0b38d18908f36d46c781711a591fce00a801702c91f9e2f6845b0c211f5e32984fd0d151efe2f684610c21117e2f6858d08be182a3ccc5350bc219b43cc47bd8a5e1ec67ec87e68f33078c2b247518a661ec439b854905a215ec181868c8e57190c2dd869a885314ec6d742818ce2360a10fcdc90e561ecc2f7821f006e3b0c01980350462383421482810caa0b0c17683030f7e0cbc0ac87d70b76190c3a887bd0d360d0431a86330cea1a043f285b7119a12a43fa83d511921e6423585088faf00c401a88cf10e60d0470f8d0f047a0d747d18ff48f7b1ecc2f785bb0c861a6c3f287f50f321d441a087bd068e211a3dec231065e056402d805900ba017c7bd9043118e14ec05c8f0d05391d4632185bb0d361f9c3f48751006200d401b8e1f1a1e1a641ae87bd047a33da3dfc0350586195401982ed0606374c01b8ec306761f5c18c87551c5e20b23aac5bb0c861a6c350c7e70fd21d441af4281843e1cac6e48e0d085200dc76188b50b76190c140867311723a244544281843e1cac6e48e0d085208c401b8ec3116a190c2dd869b0fca1fd43f987b305021d5402d805d0c6222a418983410d1a3e3c2c288b885030cec7c788b90a760a02214c2310bde00dc761805b00b200cc01a805d00be2304490865505860bb42dd86431d161efc31986730cea19fc2db8f0d1252244430583d5053a114c04f843311ee1a842ef83950fda1dd421447bf84620b0c197800f001a059411882c3065e056446c86430b7600d432a803305da016c02c804f0026017402f86a10fda1f943e887f50f7e1e64821853b1e1a24a414e866d0172066447b83a518f614ec49485df006e32f431c85331c76150c3448fd109ae2442821c5b70c7e0f54820c4690a113a2e6e988390fae0c647174e0d8ce217e26e8c73d0e4f1f443934dc98e56016c166805d06261ecc19c8dc8850317bc2c285770502367a6e4c033006a36ae70e8d79059e398a67bc58510f1307e3a287ea90a30f6c75e472b99ee18cc29d821f006e3b0c019803110a238343958d8306a6374460f88891ba60c644058d8798322fdc692c1671879307e027805d1f0214ec02c8dab183e323c0f188b906620ad443c82a318a9307e29d8c811ba6078c45c485199ee14ec10f80371d863a2c319862d00b60b3402e83130d1a15ec29d80371d8637246c183531ba234946c3863300b60b3402e8313006e3b0c29d8dc91b060d4c6e88c1f0632013c7c088509ba3016c02c81b490a3003402c804f0176016c166805d0626214260fc033006a307c63782cf194133de10f8cf71ba13c263f985bb1e1137466e880371d86013c008805d03d636bc706ce0d207f0d041a2888a9c1b013c02e801103d6383444b88991f9f16ec32186989c1b00cc01a8e0d1172234432a82c31ba619a4176833106063ae443c4e0d8bca00cc01a86651f1e) (ReplayFast.packedGroup 6 0x470e2c083a4a38301c405280910dc61bb28dfc107231e048a8dec06108cd46ee03b80d3017946e603d80df01313bbe8278e8f09ae04ac77751b78426076a8dac21503b146ce15c91b1860a0b428d7c19101c23c428d6c551072146ae2c886b2a35301d405251a7877633428d2c0d7050e10ba747d04f09b523be1e088ee9cd33a3c73483591cad40d681a86b6a1bf0b0c19690df0651468e115919d22d146860a8811aa33f08ac195519d8c620cb28cdc2cb06594666399869ca32f1394082846b0911465606d809ca327051c099519181aa03028c7c6f90e0546362f286b29a4f05c4693518b8e760b4a8c4c65b06660b0c35485a90659461e3269185860a0ae48c1c10505a545be19f916ea22b0ae488a51819f463ba28bfc6710d821a3c19d8e96a2fb080c36d517b86a208c42fc8637065d45e63228ecea2ef139429551378b7a44da8bac231065d45ce1ec83f6a2e30414245516d8db645b2387cfb10e1d45be08f866f22b945b63ca84f08f571eac295516b8c9e1a2a8b4c5d7066a1aa28b3c64f0d5145962e0869ea2c703dc09751618c421664281515f86863e9a8aec30505720bf28adc34304424432766c7fd0fde3b328acc6170d35455e330863ea2ab018408a51538be619ec1d08574a2a3072c3258548a29f19d4345514d86963c128a5c34d2293179435b51478c8a1a728a2c65b0d51450e1138262a283089c14c513f844e16da89ec1cb05a144ee0ad913988da141289bc3790a9544d616190511e8144ce18e863ea26337bc18c8dbaa25f3e442db512d81420f5c13c86d10b4144ae34d87330d6944a6828832ca24f197c77151258b3a140a891c6470d3509062e18240a243191c763cec71ed5447e0a2812ca23b0b0c196511b83aa155a88cc1e304e5445e7ac87989fd33fa417d51158a6a19b480b511385860ca2888c7ad0d6936be2f38dae9dab197476a510f8c8e1a72886c0a10bce09d2885c6dd0fc944260ac85069f3b11ac7ce442b87b602842f3842aa20f052c09951058e321e8a881c0db083518a639f8628a2030f8429050ff841e07c287ec06300ce06ba87dc1b11c0143e623a84a6a1ef0b0c17550f59bce37b418c8db6a1e7114c29650f1828e04b2877c1d50ba61572876c64520e23d3c3fa50eb8bf616da874c46b090d439e33384e521cb1ad476cced90a55438e1158326a1c30b0c31f50df84620d5a800d00108ad43763d087fd0d69436e321869aa1b308ac7a050d7846a435611b8f98a1a701ec78950d1839a097a861c46d2185433e3f7871102d541b62c1906c86db0db41c450cd82b20cba865cec70a0616542cc90c98d361ccc35850c78c9a405a861c645095a3b1c28187f72185431675985032187166435850c182b606ca85fc5cf0b061a9c34584951dc5399e3d085049b33399c2588d98a1733e0c85c81eaa17b1ccc34d50bb8f0a1fba85cc1bb0aad42de1b483a2a16b41c422a87bc8f070de424383f30ee21e0a056c233015a0a62859c38b094542c66fe8df9084634ca857c21103d542b63f7869aa1573d0c854c2d90225429e31f84dd01f24252852c4851afd428e7b98502a1430dec3a6804ca133173c32b86a69bff0f141e3868a8b1737fc6fc84b11b2915562c585548faf19d427c806b00d2019432984750fae3c7c1e69098a13f1f543fb509d84620a7236fc7a10dbd426e03f80baa13312a426e80ef0259425e07b9095829204b2849c4e51fc712b47f1509184320c4a847c299053608bc0f7508d89661e243ce508b829e044a844c231064d421e83485068ea3072c3a8508580fe030a836c5d120d9420e7a181129e2f16f478b50818fee3dcc3fa44ad9ee61b2c256507f86f213942358649090d41f609287010d9141ee2ea86a6a0f301fc05e507789c61a4a83acef30a551ede2a384870f0a1eda839c50f0d4d41c62e0869aa0df174432e906d870e3b8a3efc4550fbd41ae2e0905b20d33d3c34d506781b20302832c7750f3d418e2ea86a8a0c317dc7dc505f8baa142c353505d81c606ba82dc46f20ab0f64281504d8a160e32825c21303bd40ae327868ca0470f6c281501d890e3f063b1879c9e6303dc0964f1982b60f642834f1786f2151a757c5f70d7d3a2e06b80c09b5f08843c044498b5a1122477c369074d1fd61ec8ebc8ea3192c3a847e98336059222cc03f08b110be020905485530aa421747e38a723a2a2aac5390aa91f860238f308fbf177c75747dd87f641323edc53520951f6601d901c8fa714d481547d1808a408a3e7c21911dd1f3633a8dae8f8b052418947af829e3c5a3bec2151e31151e2998546820f00ac08345638a6a158a1bdc02f06f50df6017837c812700a4049408f8052023a048c0290121049601d8124824700ec091412180760482085c02b0215028e01c80a2814f00e405340a580720292055c039015502a601c80a883cb00f40f2410d805604320f3c03d03cd04260158108873300fc1cc439b807e0e6a1cbc03f072d0e7601f839c8acb14d42b247238fd21c8a36ec7f50db91d063fa874080171f3c00547618f9e1d8238ec7cf0e391b9e3e786e68de31f3c37847698f9e1df23b3c7cf0ed11d7e3ee875e8e371f7438d47058fba1c1237dc7dd0df51d6e3ee87668e931d6c3a4473f8eb61cfa394c75b0e511c663ad87188e271d6c389478d8f5e1e323c2c7af0f09))) (q (q (ReplayFast.packedGroup 6 0x1f5e2f58fa90ce21b1230ac7d712ee48f430a923f12e91f5e2138fb88c2b109c30a8fb912ed18562e484270cea193c92386a906661dcc4b98fd70ff21d8c39d86230d16486427b861512d5188e4b1894b0b12487c4b881cb1c4918564b1894b0c3a39bc30a8ec30b123f641bb922709c6121c31382d08c2b258c4a58971039638940efc21503bd109e3eb89770c2a25b421382c30caa188c4b986650bba2034405867520a225941a086b30fee1b2c784921b22693c262138333245a25d2311c6752461109e4b187d712ee18544b6861d248625c4213894b0396188c4ba85c90ee625cc7eb92290ff11dce2148d9f248a083491546238b7e072c33a861d1da21fb43f587e520621cec75985491fae15ec4b985e91e1a15d44b484bf0bc61a4c86483030c460b42213c61512da19d43eb89770c3a173492389750b763c244b9853b0bd23c342c292450aea3cb44b4845307260f542f184270ee61a6a784d24712ea1f5c4bb8f091fad4926365872aa48f193c8b452458bd2161430552438cea49062e38fe58ca216247f2523f8c3a1a7291ec7e51f623acc7eb89731e1a3b7c4b452318a7617a42c28f210ae9486e196819b06ad484629d867b126545fe2548411094d429e2bd87b48faf18544b6851b0cf206c428b8969101631a48bf847509ee1f5c6f886530c7e1a2c85382c3059616142b5908b095145fe4b785eb12d6381442885110f463ec432787590f4e14ac271917ea2af17244b3c333228924ce23a91568c2b259c499861512ee336e1a982808c2b187430a8ca7a42a25d230ac46f0b92199c4b786150d621fdc32786a71ee648444b584e5246a0ccc4b192310cce185435887f90c3a48d419989630c9e0cd44a585c90e76486c80b82d1194e336c3449226a43748d4199921b12c548d691a8975247717248b352358c3a4856333846f21953e860e586289ce311bc91c461592ce24cc30a897706a614747f989690bbe25ca30ad23508de166490a46138c2a168c309496782de12bc290852302de18740d88e7112ea41ac4b3845b0b960f842fb816f095e31a43f3860b12ca3d9410d811f056a365403081329ce305bc2578965023e36547d08133231205247388962a4731a6c7a79022a46f44543ce52358cde2592919c11f1b2142960a481329d63142c7584f2b8a763caa74dce9b214a3aa2769c65d1da548c61828964a433193c2e486a912ca0c1490c522f86821aca916c61d06623b3c4a5522b81ca0ad2914c73b23662592913c1c70396155c4b852258b0217a43054fb98bd63ee2911c7c70e4118a68d982b90c514886818879ea43f085c0ef521da1161a3a90dc2b912c9187630e896ea41f160c34842fd823a0bf285cd0231d5f1e843f7869e8c833d3c282461da17225dc3388fbf0c3a25d432389630c8625c4322896b217225dc30d86411d5e14744b490230f421fbc90e4eaf8a7219c40d88eaf050142fe2898e049d5f24cc6f4831512ca18fc23a847912da04d4907461d8b9242e44bb86711f7e190485c89770d4e1aa44b2861d12d2186c75789330a3625b41ed85030f3e1dd490c90b912ee19c4320864d0c9625ac4b8905f217e259c3ef89729d5f190485c89770d4e1aa44b2861d0ce23abc19989630c9a192c4b5897109ee3f62757c16f0a41187685c89770ce2186c2fb8eaf0a3a145c360893312da0cec08f861d0f3a48444b5864d24330ccc4b1461d8c3a185c30d86410e8a1e2417e84b50606138c34750b9a43225c43258963217225d42e4921ea43342e44ba92190c3619042e7922112c619344b586a720aa1e843fe8ec3092a3f64339921aa44342e44ba85cf243f42e49108974a1731904321864712e2258c85c87f70d9648762e385890aae07547fa894aa173190c4b886411fae25cc2c185c7217210a290cc64112ce48643fb921f12ea1914321921ca43f487c4b189670baa488632083330d51487e90c87f712ce1904326864b243b25ac4b8906d24373f5c4b9521992ce486c90c896aa43719144ba864d12c63dcc30d850502b2462290cd21912ea190482f52198c8625c490bc3871d85485628187a10ffa1ad4909c34112c94846281850b07b2259a86ac63d23f243541964ed58bb23b52907c11f1b2948361618ee705d2053c08a520b82aa41728e7ceb30d65446e2e9911a9d1f163c10f806c8d071a0c8e741278042006c0938e8ea41305243438681240f04c407dc0fb01f218fa902c07701a63c4c04c91bb0176480e1f085fb23c500260048001084602941cb86f58ed61bd2900c0d5030206b28ffc48523fb03a4085441f8b4616b420d4419883e169c20c51fb882a100c2db51f9859208d419651f7829a04528fac5d30aad47ce2a684070715180e30185fd0b6d47c61718116a3df197c2ae444f890a0d9c1bd44498892113a374c37b0e9a1ba28f6c3d1079e01ac034831323d7195434540078242001c0f251e9878e0ea28f3c065036d47962d185ad0839478e2ec913ea3c301a40db46eb80ea1baa8efc0db1c3d47768d081150caa3d0a8edc5a70b6a097a206c3fd081a16da24cc201005a00ec09d86da891f123c24c863ea3b315441c640fd81fa18fa8ebc0e9021147560df81daa3a7082c0f551d18ca2155a8e7c67d0c7d47360788114a387470c1c551cb81d6059c08451c9886a13441d151c780f202628e2c08502c9) (ReplayFast.packedGroup 6 0x4bb62e585b6a01b051c80652eb8cf2360a974c5cb07c2343c973c27f25cb035c21743f387ae0fca971d1230572442a970c62f0c6a1a3a95dc14d03590a6e8d480ed25750a4e14d85af0525168630f85a0a5bf28cc28d8ba891ff173c47f52dd8b521ab275dcf691d760da431f82c9004d4b6e3f690310a954b6629e8539071941e606a9078a5af01e478952d58bd215d2707c1cb1c1d475e09c91d6a537134409740ff861a4a6c09040fd81fe03f2969c07125a53b4e2e88ed29a6b019c69a52d3818e0242968c5d10aad06e60dc81e4a59f103404c52cd878a01b293fc07524fd4b2e34086871e854b260ba927ea58f062c0d747958886063c8dd44f38db61e5427952b5a56a04223b5c76b00994b163398574a587054c18952c182de06c2927c0df249d4afe93286e5090202441f68388a57b19fc31f52bb9dc2048295cc1550ec94ade2af81eea56b1bfc3cb84f0a56715bc0f752a382ce4a8a958c3cd07194abe1e383a68ba7075c2e981daa55b036c04c52ab86d20f041c452a98812119a953c3cb0a014a9606783f101214a8e0398090a5430ec41cb529f843a01b294ec15501aa06d294dc74b0e11458e0bf9162a53301c406380a4a52f16242e3860ca52b0f141d1529380ee034c04c523fa3760d3c91f485990b621640364e0b8caa382a948c00f002e01b2947c00d002a01b26fdcdfb02294a367a18114a5170dac1c55289822637ee6fd8f42a50f19d433983a6822f045c16c82e50c7d4a1603d807d0b6d4a0e2a8838aa3b30f348ec528184de028a881c20b220549fe21180a4a4fb05c413580a2a35305c48d452658056499293dc02b02820eec932509b832e426a049c07107e2024a830c0d31e251d9601880db00d910ce219843b0b6d1d761d78367072e0dec3ae87649d6f145c830428b8cd20d041828eb684ff09fc14585b6a4f312c4091527781d60b3c0835275804a076a8bec02d027a00ec1df917ca4e710fc8224ef980ca3be2938c44320f149be23a84f70ca612a2936c3c1088642da3b7c0e50edd0a0e14181ed003a02fa935c075014549a617284a11a89499e32d865703b5323612f826501ba02623f1c5d70c5a1f8c3544c79827203a409041fd83fa323463c52658db61bf4084526381a6498603b80baa4bf00d40188264811f01cc04751b78a7214fc8db525d80d2479a608c0d10192304292dc1b718ad4136826838aa4b305140778114a4af038492ac14d036d494e0c7829ca4a3053406d81b6a49f102c04c41fd840607f46354caf8ac232ba086c6d50df20432926c49f08220e3a925c01500a20262921c2e3187d48fe03b80be902b0f1440a523d828e48d60c481aca463053408d522d81e20462915c6330c5a1a32791c0c70db51d860a28760987f14e429f8f22982f310c61f82cf182d446e31986390a7614f426e84db086a0e92058c0b108993f067e084888f6f16f41bc87b69e6b32f42428cdc9b1714e429e838d20be3cd23f1c3370bae1f8a678c5390a7a12541c648158a7614f425f83a68fc718cc31687e30d1a33c463447e38b56163c40a805905661f8c06f8610902b31a46c5911a8f9719b419e879903c61f2a408c811102a01b290cc80b101a01b2904c40507920e2a6a2c14f023533c66a2815319e1446e319862d1a8a387c34750af81be119a83bc58d0c1537fe319862d1bfd3c8e10a81da9abb192c2a182d09ab7315c62882cf1831355670f8c689aa7331466b84b1187535166a290029aa30aac3064459884611626a7c21d0625351603180e101b61f8a69ac063036d347e24b91a09a370f6c28348ff8cae1ab245bc65f2235052e01d814b1a3d13362d185a90531131e27887670f29052e60a803f007a354c69e84cd0ade15cc0a5868b0d1a131c90445d38ba63b8a266c03d1a7a00fc6a98c15116e07bc01081c30296133479181308297194c0a548b7807e354c0358067116e355426383a7004604c245bc03d1a7a083c10890768ec303bc089457186d20e320a5c03f1aa6052c2688d5a89ab1d843ca414b89aa00f469e803f1aa63cf46ae814b1aaa22dc034806b02620084077857103dd22de0a58d55007e354c01e8d3d1e7a357445b922b026122de26a803f1aa6008c01080ef074e15c668d803f1aa600f469e85710c56195475d8651215e354469a84850a8623fa0a5c03f1aa600f469e8f3d1aba13540a5813101de195475d86870ca2346c6a88d451e8e34d41678543116d135601e8d3d007e354c60a84d50296131c1e28131004603ec2b983a689ab34cc01e8d3d007e354c90c803d1a7a00fc6a98c1509aa008c01080f903de133403583a689ab051c01e8d3d007e354c60a8131025a13340c481c31a9e07bc106820f1a860d646a244cd899a135431f4f2380d2019c791522b82921a4a914c20f03dd489e0778145026148662b785730d15440e0dd81d6a0bf196482f50c981ba3c4a857c1db1e8e085c2bb4f09859208d41934ca7829a044a4bac579215e15d24b6c55d042e3b8a4b5c5d904c9259606e80e50835258e07191029297172c232862381b6107230ec0d52135181e30386010b6d185602180410355109e4b58977084e18549098e948c2b25ac4bb861512da199c30e833b0d6a25943fc873b246a329c213861d0b920ccc19a864f12c6188c4a59227236525ce0708e1e92e311bc284496b884e)) (q (ReplayFast.packedGroup 6 0xe2699e838892eb08841519118828b1bc4051412f828a04ba2f9c3a10cf617cc4ba53bd86820d1456453bb868a46329dcd0810d694c9e8409326a2b70a8c8ad53b78cf644a23e4c5350bc2078c3e44f6f9ede1fd2839c65b20e54ed63d087f4a767036c80153b183c6159a9d7cf7322494eb62f6845b0c1d4eae28f8d7ea1bb4374492537f88b64dfc9ab53a58bca4e929d4cef120454e9e0d481a500fe02fa9d2c5e315b946662f2834523321aca9d1c5ef1f6d4e8673f8e77090a35e2979c5ef25e54e7e1e384d89f67116c28c8fb2a73b4ba43f35377a6ee0cba992c45b264916062c0860e8d8b19e428d86c4a6af172c22d9356a5bf4b7c5198517148d4b7e0b7851d25bd0dc61b883a2a7372cec1bc8b68a733116c1f0841aa72f0f241c85395a0ea21429c9c7290f454e460aa81b4a71f0d4484445758be215d289fc5d70fc644fa81cc45520721fd299ec037006a15721c4d33d07114e3619f835e9de714ac77987f4a71701440135389814234b298bc5c31d9e0a8c11093170fd94e1e34e93858e7e1fc29c1c5ef06ad4e0631c92eea6ff3d34225537d84420a8c9aa537ba50a026a7adc7e51f624d2423687eb0ec61fb43b88f5b22e54de654582a315b54dde1158338a6eb0cbc19582c306714dc69b88deaa6e7059c67e5371863237929b7c105118146168c288d8a6db08c41a7832aa6d70b0c99453698c6218dc3485367860a0d729b2c5e70f014d8e18282d2a6c3011402385788e3b16d413041e583ca1c74383416982b605a2083c3591bd503ae0758106891700ac017848aa6bf3d0c08c535d8b7e151a9adc71302d14d660c181aca62f1c9c12151ef9cc235146bb4f5b82ce122a139c2731eb615922abc2c504524c5a1c4d1ef0aae0f341c4535787c210729aac08d0b8a090a9a9c06700c20ad21f5c21905690dae1b583eaa6a3053c8e6534f84560b0c198832ca1b30cc486c534d87b614229a5c2310655104e52b8a1b03c627e2200c401082616da8bac35122e94d262369346a0b340c43b89058a68f0f642845345a50a02629a1d1b313353236646807904c94d0606e809ca67f168c2d68416a5bb4b74196533d83a2009a99dc36b07114ce61a7931a8ab7155c2ad83c106d217441c4533795f60cf45bc533588da14228a0c2632526450223fc043008206a21b9c37308fd3f5614a8fd505394cce1648021065d27ee4fd833d14394cc623687d492db15744b681d6a65f0aac7af532d868e1e6a995c5cb0bda0f8468784471e9a15c420d4fb38bf63eca994c231069e0cba993c3470d694c961f085cb1a1e3d3420e5323868e1ada7bacf6708de3dd2990c079013546d6161932101e23b9c8da82eaa6430b0c90681d900ce085408a82eaa63f1734308531d85f609cc3988746a1a308a4868531b84623d02097c0ef025d4c668528133028a0baa2a4c5bb0c86152298bc1cd03894c560ad8f6aa6271734115825ea60300848fc52ff854608847e84ecb8b7a14cc0e582210f8e1c8476552f3844e17342db4021803a00840b2508787b2421a680c08d1a013f762eb822b1fb94b2639487f0a17b42f4359512d8bce44b2747c58d1d1d3bbe28c8eeea02714d480952b582824ad207fc13b01fd045e0a781169abf011c6af43f587b20fd21bec3b306f94ace1df92fea1d31914874429b82e20a6a941c0cb259149f603a927ca4ff06440d8400981960022093c05b024d447e077911ea01b010c8065277827e49da93cc0cb24fd49c609e92788127032c049523f830a06ba141c0d70505470606391c0889f0ecc22751ff827a47fa912c217260147ce1e891f2886f0f1c21b40d381a648fa8f8c3cd2505472610892b2a34706649385143829e47c2877c5c7244942de1e191c8a0db0cd48d150618ca241b23edc6650fb51f6609c87d88fa719943e947778cf21dda3e8c20d0fa11ebe01987ae9e9b01dc830414b8072052a2b8c3c10ae133c61e58cf09d6317547584f3b878242da1b7c3c306dd15ae1e0856a92d700d479d48b7858e4bca35cc2ab22850cde19b91448b73162445b41d58d724c545e685eb04564c4c5e585bb0b822f1c5c28f4d262e16e419881d521de10044b545b9a6264c545e68bcb0b762f1c2dc86711fc94c5e2dd8651178d4c5635c9315170a17049238bcaa62b1ae41159313179616ec5e3853925de2e8c2c488b7163e443c36987e51f623b7a989d2470d732a5c2df8bc70b862f2c2e28b8521321ae42028ec28d732a5c2df8bc70b721ae45e685eb2623162430546b98b722a5c2e28b850b7e2f1c2e18bcb0cae42649888bc90a721ae457385ef046216dc1ff8ec2a623160491284051dc51ae62e18bcb0b7e2f1c77f8333163e1ae45aa530f9de21aca13cc2790b3e10b27fdc2191ff50df609e836709620df426ac4d509e14b463ea874305f50b960a7811b05ca4a321c6c38925a20e32364c3bb01a21b22986c0df01394c2e32e855aa6130f0c21a83a8a60f00ec09e86d8a24f075c89381d8a60b01ac03285ef05694c0e2f6860f0b4e113280fc4f1203e048a8d6c3cd23594c062a881daa5ff082497ec1430db14bee2e6860ea5f3037496b52f78dc64b4a00cc01907151dbe0718e1e810f086c3b74085810e02142db52f5810e0faa21bc569086e0e927c1cf8303dd4bce1628026a5e3039423351d38376474a977c5ed07c2) (ReplayFast.packedGroup 6 0x52b2a5cc147035952de0b78fef18d152d620e80dd1ff514a6294872aa9673b3c96492fe8a8f40a42a354b198f6327411e8c0a9f0308447c054af836e3152a3ac53b0a7a51d2a56c3cb25b1094629c853f04a252ae10981d8a6df4dbc41c54a9966627740828bd29b9716a42d7860c87d703841f545679fae3d642b34cfd9b96376411e8cfca94f3d3c8a347238e461cb2a52c6651de14dde9bb83289b9f00d46e74d73839604146b954a38a223a0aa50d18b0d35527e27b868aa93b13dc33a8475029e052493784dd209a0e7c2b5549b8b1a163c03654999ee61b2c82a861b20e13f362f6804700820f847e646778be219dc9b0507b8c9e41eaa4bc3db1ee952562f685a70862182aa49c585258952463348341206d4e1e2e183451f0e46328c1c647270e460a2adc6510b06156aa47c27f085d52362588da4a917026404e85cd25094b3602392cca9130f841bf93dea01f0f6c7f0900f1ead09de082816884e309dc2cd8270a90f14fc0f98c8aa5a30ae4326830525a14f56199931aa33b11b432693d48d5b175c19a822b233a1ab29a6c46f26993d5e3358f56a18f11b486340b587d202d42284f7f8a6616ec7bf872aa26f1f9434f4f899f12409c89b50db8b7a436aa42c21703b1520e1648235065d33be0468ceea39f179477594770e9e185c8e7547d87b251f2867d0cf1da1520611082a30f9151fe1c184aaa8fb141ca3dc70f03654fc67598fb108de4fc47b34f578bbe3d5a16ac64d020a0b528cdc119245a466aa3cc5c1224515de19f8ee88aeb195401a803305d90bbe32a82e905ca0bba2adc6770be215d42ad85769e2b08ac1988f1484f3179c05082789f8f17ac7e354779d9e3e8c7755475878e0e92a35c53328d51ae62e686b8a8e716ec9e25471867a3baaa37c24b21914bc630592f10c1943a672885431c2541e60c09078a1770de47c490bb21d151b61a28ac4a89714b406880cf048543167d890c49de32144778944aa8d716fc6d7546987ca4322a33c347068224daa32c3450d6d518e1a08f04a2930d148a447338e661ada351c5bb0d4551868e3822b04c508ee2cf823aa8bf0de42dd8f5b0d35517675e87a11d99516e23584e5090d516633390c2a8af1994861544da89a1fd2a2ac03f007a159aa29c5cb274551463598733228d513e2e585cd15115136832842aa897178c358530fa61e2492a24c3db28713c061a18f00a88f194c34754438ca2510a11dc23b07ed511639d82d4a88717ac3388554a1cb0d1c8725441878a0e9aa1fc6750d2150f62e086210c2e41a482a4feb8c4241522aac5c70b124a5c7ec85550c163fac34650ad8f5a3dac88886b70f42185c2c890aca877190c767529f87a24a7aa1cc5e31ee90fd62e2808d07e950de82d8fb10f4e3bb2a1ac51d0fad50ce3338fb11d661ac42cc8fe0a86311bc85c542f8af645427e0c851020a11b47e0542d8c9e4462a15c52d06c2114c14f8610a8530ae432687d4a84f19a47b7522f8cd248baa12c47509ee136aa11c5071de23c12a10c447089602e4291541f841a070413d81ea800f1c1438d8006a83b01c4051541b826604b433a80faa833193c35354179cae35d42428e50a82b053479354138dfa042a99cc3e108b6105a851c2c304624ce4196808502c91c361ec90a28017002c386815ea823172c994863b1f0a4e8aa07c45b0bda3f1a875c23121d5503623790228a931524813872aa7b317bc11382ab27b14f9e2f7822705564f9c13153d9a7b20a5aa05c0e924c950261ec87809ec33d848818576a66708d4999528380ea4a0a93ec0c924f900261d88008824f014c09345818b8e1602a03c66727d544de32491368acf19942b353998b964e6278bc6491e2d45462df91509fbb0cd47ee52e38c8e4b8a75dc0471d7550162e5860ca80316f4a00533d879e119a2bac6770ae9156e8e9855a896f00fc01d84b68b9f173c99e5403819e4002a00c37907e53bde05c8ef687e711541f951bf81d246fa9ffc2ab25f54ff61b4838aa7f71bec8eb52538322494a6a8c5cd0bde35429fbc5ed089516062f48580a25f17b489746618cc2128c253838527ed48960dd9224a7f30f2c2555081a1021aca9d4d3a927d54fde088806ca283089c8a043378bae0cda9fac56b09b94fce11385ef05560a529f8c5990a114fbe2f78296a7db0a7c1ae53eb8bc61aca9f4c227052d4f9e94982968dbb091c12985b68a6f14dc15f86dca7cb08ac15a465f8b8e0e2632f83888b2711b42c953cf87c24f3a89fc5fb227d4f8e2f6939ca7c303e409a51ab8b9a18322c9d1ab0b26165c85e520d85860bbc078920ca21714cc885872aa7bf0e7c1ba52a1808601040d0518ba3161faa3b5c76b25414f761e18466a7ab041436e93d4815f02bc84751258fd61f9480b8fb122494f6e07d8134a7b34a4c13053d786663d042d48966a7ab1cdc16953d3842207c28d5c7d5202e1fdc3f591aa847f08ec11f8780a7a3179489ac9251de23d9a32dc65b066644d27d9c3e11f654cae22d932aa55b01e495653cf8bda116c9bf8571082d4f3680b879d0a053afe29985bd1d7d0f5e2f383d70f8d4d961ed9364a7971a6c2ca93349dc7171c77153c98b9a09828d5d1ab0d350e061c08374a78f173413145678bba159a9e2d06910a10a0e1068282a787035405e53c1a61a4d0430853bf8cf218fa88cc5c90d4d)))) (q (q (q (ReplayFast.packedGroup 6 0x14e429d853f003602f403181ef03b60a9c14a40b382da18742d585b30a7602cc3798f0f052a06b418c8c3c8de71874016852f98420a9e18c8c1682db067c5ff8afb0a722be401686330b56169429f862d054e05b4a42860f08a61cac3f786cf0d22138c2978af682db067c15386f312ee29945ff8afb0a7614fc0f9802d0c7618b41768103181a303c0b68c9318fa0d5c0c482f5185d05b653289770206303c0a6853915f216ac2d2872b0fde1c440db80e30c1e05b42bd823d0a91303e29c8af90e561fbc3888c5518a208f40b64c0d94ca00b4a60925118ad1bce532853915f200b429f81dd181e2afa153c19f0a7614fc0f9861d005a08e41988abf060a328c6488c7f06ae0c640fc8c43187e30c462b818d181a032493e86f3054d30fe0c48c5697ff18741998bfe986b00b49154bff97fe30ce0168ca8983706340da4bff9976067c1828abf069e3f6a5f9c53b0a7e2ace10881ee8c3b067c655802d19420c14016861d157e0d3c0d88c588c3b18ec2d9832d19422acc29d862d0aea0ba417594d11e1e1872559c043008a30ca396cc4118560bd4621461da23e30ca0cfc02d0b6618ec29c853b033e1874196872d03c62fbc4ed8ab30fc609549a78bf31662190c2dd82b9060a310c5ff816729412ace30e819f0c7616cc19682510e5a078c29d853917de00b45598c0f16620ccc5f9864328ed303e18281cb18d91cb629d853f04ce07cc0168c7f060a18ec2d9861d065a14e460789db13ae262c2f08331066625844ee903d24921cb2607c53b0a7e099c0f9861d188218ec2d9832d033e303c12a8bf902ce306c92b8c52981f067c133853b0a7e07cc6298929a6a63d1230ec53b0a7e099c0f9861d19060d5c0c18c528c3b067c133802d0a76536c0f1892929a20d5c65182f518b630d40a38fee833f099c29d8c3f29b6078c494819f29a20d5c62d8c930c3a09ac607419f84ce00b42d9863b065e0d5c0cf8c9105ea30bc0c48c54833f18ec2d9832f0a76078c016826b05462acc9a78b31060a30340cf8ca4987f14ec29f826703e6320c1ab853b0a7e099c0f98c530322322a619cc3305ea32021f5c06900d60c4a016d1ed07d618cc3168edb005a362c8f6492382a60c4c031900283fb32bc65f41d398e63172016d1ed07d600b44979047006e14e429e8cf107960e2c2d585b10b4a074ca5a860e805b0fac2d585a50c1614e429e91ed005a0f2c1c58923006e0fac0e9c5ab0b4a11947fd860c805b248ca6e83eb03a607f48f680370b5614e42d2853b0a7a30fc1e0856b0ae20e2c21083ed08b6183c3e78cc318c2332424f841118be3144629802d007a30645fb81412805332610c85b10c721694316841d094e037479f4cc399860efc1de8cca9987469c66c4c3f924630fc661829f0a7614e45f783030e561fc43ac8362998714ec29c8bef0c862ddc0e991ed07d616ac31c85b30b4a14f4316860f079232d496c838b094e1024232810304c23cfc559830f1d9e2cc43f582b90396511261fc92323da53741f585390a7a30fc6618caf07920e2c232900318e5330ea6e83eb23da16ac2d284530c1e330c0348f4518e5330e01b87cf18e532d629c853d241132be6688561190d31ce629856118cd30fe8f68c3f25b201948018c5c987f074c63991ed07d60c0c2d586390b6614e42d2853d0c5a30fc0358219061e0e2c3078c95080a102425382611806040c11e8ab114da29fc32182b923161caa61fc3eb124647b401b86390a7214f43168c3f071632bc2028465200d32be2d585a50c1e1f3c62e4c3fa3da0e142898cc2924753741f5853b008e24ac6648ce483a7085429f853903b21f8c61f82df038e47b41bb94dd07d616ac2d2853b0622248c657892f17e62de40e983c90c1e0aac57d81e3067a320c90d8c8a995f16ec32192db0e55248e29f8539042a076461f82df23da53741f5853b12462fbc0e983c1195e32d2a6ec53b0a7e48a28f6d4dd07d616942d5860d04a2182c07282190c6647b429c904702ae150c7fe54dd87d618cc316868b07d616ac2d294dd079e182aa6ec15729ba0fac2d585a50a7614fc29e862d0c161834354821901ca07bc948928f043e009c966892b1993323c2b08cc8a9bb0fac672425fa9a24ca20e9c5a50b66497c2d5806d05664bec0e9825ea9b7236c49581e3114d32be6578c80a9b30b846a2454399ca32f42a18c7aa9a305840b18f68a43716cc31d921aa4a7066c19651af8b5616cc2d282af052e036430843eb87d614ec29f821d03de16ac2d991af052a0a7406b92531e2231a2929c5ab0b6631a49298ce2a35f0fac2d985ab0a7614fc10e81ef235e182414b80d918d253260c68f10a35f31a465691af19c50fae10e94d106260fac10e835729a20c4c634818320064d3ca6454d786622aaa1f5cc690b5616941f5900b0c210fae86c83eaa9ab0874319862d204232b2a69c21d062653460a98c68a99f4a3c78954cd8a7214fca5554cb8b6214e42d2853d209a10741c54cb1a2fe0e2a656c5ab0b4a1842600cc01195a0fc46584f359e6a30a2a64c5ab0b4a0faca63c0e30c214e2e29f853d00b24e2a0f6c21103d934966928c18a98b0ec493254c380ba016415a54c1992231b411e8bfe98e30ddc2544c2198e2328c1678c20a97f18cc316868e83a700d42d985a504c6074c06f806ca97b10241c554bb8936) (ReplayFast.packedGroup 6 0x187463094bb1832475c61681d318ae04fc10486d883a7537463383b50726074c1ce84af214918761da80390c7218b427192b3094e315c9218c5104064c1c88f8c2c82db0e4c330809f0b5616c4229844b02da32f463183930a7214f44d8861d0af60f3482689778a8e26d230ec53b136616ac2d281d3054e183a0b6ccbd02da152e06d861d070a06da0e4d25d071505b665e86610b620e4c2d5809f08a6112c0b681c919e23f7c319863909ae2ffc6a989ac839314e42d885a50a7a10741c2838b00ca48fc66f416d8b620e4c2d5809f08a6112c65e881f006e169470b897702da1074406416d997a0e4c2d885ab013e114c225881f006e385c4bb8bab0c6618e4316863b20a6152c4a980e7019600e4678816d180e335c0a385390a7e062c96390fd01c2076464c823d18e905b6240816d12a614e44d8853f184e49ec0fa81c903b231da5d5c633013e18e4316881f0c7600dc829814725b252b44d58065258e135c4d68cd709ca26ba4bbc3930c6618e429c853d297603bc26e89ad12ee127c96c838f135626bc7d783ed09ca05bc8e08c0692ef33542588c388a9716c42d5844b0a7226c43f189b50b76190c4bb814d205214e44d887e3136a190c2dd85b30b4a152a4bbc53913621f8c4da86430b76207c65e80370c6618e42d9863b0b4a18b482981470d361fb4818854b8a96071c7a28260901b18e429c853d0c5a0e3c1c583cb094d1de610882968e6b0e140d64661997a25dc330873518c6303c2d585390a7a33c49268411111a0e2c0328c59013a095497d47358c6614e429e862d17ee3494a5d8c6318b2127ca6c92b10d2119864bb8cbd0cc21de439a849f25b2019492a4735997a027c3bc880d0e6a16c42d98089006e18cc31c863b0c5a2eac080905327162eb602981b69757027c3bc8bab2326062c6048167184d2eae4068cf10c6618e426b816d09b9203665a80370b5616c431c863b0a7214ec023856b11de15c470b844d093e1344080473597ea031c0148cbd0ef232d46248cf1189600e404f80370c6616ac2d886390c7618b42258c47084620345d584dd20a61cd46154bab8b6232f465a85ab089600dc0218e17175604ac0d84bab989a062c290480d988e32d46248cf118960eec31986390a7214ec29e849f071e4ac492c83ed189e1374615813d09622eac4068bac8ef30e148f385b10a72169429e838b083a038c70f863925b218b425385a50b6214e429e838b0a5e10721c2c0370c7214e429e806900ce014c030815525b20e141c541278b6616c404480370c6618e431d85390b4a14ec29f853d0c5a011c1e088ef1c2e0e2c20e845d086a049c0d7812b1dde52ec829412782aa049a375c6eb0ef119864bb8cbd01b614e429e8661082247841c5466181b6387c06d8c21036e00dc31c806900ce014c96c83858cc218e43168385094e05349488112984318e406d85390a7a18b41c7838b013a0264253806900364d3c089461d81b6104430e4c17a0061a42607c5390a7a0f24a5e497792ee338a606cccf084633122a3c6430b76151a5ffc14722c525de7ef8c68914f18cc316821b2042014c7f7488d8c7214e429e862d079a32c4958485b895e1482406c57d20011cb617c888c8e23125c28846f388164c3230ec09d0fc6144a297c14d20110bc654e808d171d0bae0c181b0852b038ca5c428783c62032128c2872135067e0a9935882db062c0d840b38c7618b412882eb236d025e1a0888a80ff3b747c7402d805a025c61982f106b2323c1538c9c805b0a5404b833b0b5616cc0b682a701662b4414e88db005a0aac53f94cd00fe14e45b9802d0c7618b40cf407fa99a18ec316852f0c7601fc71c42958c5a05b43f194cd14fe14e45b9802d0c7631ec63481cb1612495c176416d8b5614ec04b853f067616cc0598ad1052a07bc0338063295e00b404b853b0b560cec2d980b315a20a5429f81ef00ce018c1ac925a8167236446d8097067616cc31d8343065e534450e4097805a18cc2d585a50c5a025c634868f298e387a04bccb7016605b45bc80b30b4a18b43538c350436094446c88db0a722dcc01686330c761a3c2c68cf1202232f404b8b4306f22d7424b861c812f00b4319862d0d1e02cc46c85a50d4e30d410d88db0b1a4044678860904a218ec04b81510c3b0bb46ad8b0882db14e40598b73053e05b20cfc2e91cca2c22059c0b30c3a2ffc0cf802d0c661694316868d043e086c2c686f3114e408463446f38b4a087c12f86f300a652dc42d46f38b4a0aac15391af0c6618b4016868d0d1e094431d8e8f02a214be1768338812f16c42d2896508364a3c04b42a78a7614fc10681ee84bf097c02285ab0b660d3c7ff825e82db3e9439540b3816605b42d985ab208618ec01681db04be3f6a147c51118c5097e31d825e83b715d446040b382da02cc1a7802d03620c1462b40b3816605642d9863b065d02ce2d985ab02da410c016853b01660d3c14a8299188a3c3c03f8c2081670b342d985ab02da410c016853b0a7e02cc3b081db052e07bc0338f27060a310a0edc07f188a0a3c396407f806614fc29e807f01e2009a059c2cd02da187429c853f054e02cc03381db0de50a9e01685ab0b6614ec14c82971e1e0a9a059c5b30b5605b4821861d005a14bc05987108a5f14ec096852f006a3c3c7b4807f0e591c4616685ab0b66)) (q (ReplayFast.packedGroup 6 0x171c2ae41db8cae38340ed88e9077a417c49643bd8cae383401a8ed3124200dc019926f122211bc01886430b7648e43ad41db8cae383401b803324de244448c905b0ca6076c25484e320e9076e32b8e0d006e00cc937891108de2364337905b0f3a1e843f788f700b200d431e83bd094a076c344900326161a5449048f7857251e4496854b1242237e2999018877b383441c83ed0a26195c706854b1242123431a863d0066194c02d8031006a017446f83bd1e3a220c0ed81cb1a01237e02d805d0d1e0ccc18948a7867e3b5a446cff1281920362e090868fa305c46c847cf9a6636540b88dba8f6f36c46938d888f271414283846f07b2237a32bce0d0cad1de61aa82808ecb35ac9b98db48caf195c3b287790dc2220a3bcc90326de152c49088c100b601640198035039606dc6b047659072195c481892d1182451c3f5873b0c9a461234ac6951c051d6e9cc88f68caf195c49687358666374a32bc9030c46248439587e51f6200c401b88510fea195c47b46ed872a3d42370c335077919861988dd28caf4e644744623806e3b0a30ec6490f6d173e1bc8ec88a97195c2e743bd844e175c92f42a7808a01042da85ad05390a5e1e093fc84a30584165932883fb00a401c8f2283cb124424e863e8393092c869416d818a06da09fc367072d049e0f28120814f035c128403da9ba00fc01e8c8480e301c46348cbd006e18cc3168127027e05b41e680a682db049c823413f997a32d4670412782aa402467894bb101a00dc2d885a5083a036c0aa853f0a7a30540208077004e06bc31c863b030e060408040a99ff61a32053c68f02a6535402881b680e332f43308071014e32f4054925d25b102a665e80a9036216cc31d853b084215ac606818503220cba054ccbd0a5e32d407180a881df04e48df40a98c7218b470f84a6814f14ec210856b006e14e429e8c5d0846317c63283c9196a303c96c838b17ee12041f692d30dca1bec3c980a7297631841d980a9185a12c409e84f08153027c02180ef1c2e065488f40a7890218cc2d586390c5a306425391d7185a130c28f8521033a1b02038c661197a01c40538c5d015214e429e83c1071615c429d88ef0ad6027c2d585b1089a134461681270822318a093c3ed090216c42d28bf7083a4b4c24f86e527f63062054cc5d0a7615ac21a8c64814f32f429c853d014e0f2465a80e3181e0e2c1f680a9180618748e040a9879214ec2b588ef25b2303c0718cb5013e1cd4093817f09ee446a053c09f197a00dc31985ab0b6218e431d853b0c5a02a40b680470ad623bc053844d102a1344446813e82db027c2d585b10a72112c4d885b10b56027c22585390a7a32f405483cd256200dc319881f02da53547448cbd079a207c2bd8765299625da0b6c09f0b5616cc10d8211192a321414b826b12d102a62d585a5015205347a2860e8153152c04f816d1846331c29c853d0392300c01580a9077a16c42d5809f0896032c01c85390b4a14ec1f6841d25a633c44d989b10dca33042be81410db105b601b86330b5616c431c863b0a7214ec29e862d008e15ac1e088ef0ae211341c5881509a245fc09fcfdf20a502a604f85ab0b6218e429c853b0a7a18b465f856b078223bc2b8844d0716120440a84d107da30dc0538c2522fe475c60286fd0dce4b4a053c5ab0b6214ec2b5844d11de146429c853d07820e2c2b885a5093e188c39a40718cc2027c65e80370c6616ac2d885a50c5a0e4c0b6813f00e2029c22580a92976207c348860f24ba1f3a054c071014e33441da85b1072616ac04f844b0b6614ec0548cb9073a0a9c0fe8c87053a09bc56f439d8b56169430740a9984a16c42d5809f089614ec29f80a90fa207f44d940a98056334401c809f192e304410386e1073a332c0a086d90dca1bb40549265186e039c0c490948ddb14e429e8481071e33341f6841125a630121cec1530b6214e42d2853d079633c41ce94ac8dc3334410385b10a72169429e8385079633c4a568155073b0e2c240841d0152036c91a8c36870b18cc3168690814f18e429c853d0c5a0f2465a80e325b20e2c1f680a7238205bc1c29391094d0e160a680a70a7214f41e4838b07da47040b7905c815304e4a054071872601c406380c9070a303c3048bfc80e314e429e83cd07160fb41c980710dca1bbc9698385196a038c607860917fa0e74054861d82de1cd21cec26704d63e045fc43858a7214f41e6838b013e16ac2d8838480e314e429e83cd07160fb41c9809f0b5616c4038816f2382029c1c2c44b180a10441c2881f0eca086c10886e1192e09ac64340a7981e302a038c393013e0e7430e80a700e21b8465a80e30e69029e04f83930c3a0e7429c853d079a0e2c1f692b10c66029c37686e301221b840718f111d1206d2370c5390a7a0f341c585ab0b6216cc2258c050822207c1c289690ef21d9230ec3cd006e229a1cec3cd006e099c7c0839d190e09ac4538c96873b099c7c08c0f0c120e740148bf904d62ff21cec39d01c6099c7c0803918fa187463f820503a64e44644461d81c63c421cec0e3007209ac304839d1e2232421cec1fb03a64e4464c41d387664bf209fc5390a7a317c1e48cb5181e4b641c58bf707da00a403880c70122470437286e102de40540538267027e3e04629826b0c12315209fc6fb0eb6120401c8c67076a) (ReplayFast.packedGroup 6 0x152c49081db114621441ed879f28d6491c441465f88da013c48c854b1242193c82a837908da1924027879f0f3a40c43b18f1728b6121c2bd891109c6453a2c9d4010eda2142294c1e31ead09162e485eb0c19025e0b38dbc809f025c1a28245054614a4027866911aa199433482450472076c2e4877311a115d615183450a533b749dd4245848a013c91d887d0b9a087a122c04f048a21f42e680970bca013c01880350456198413088bd053e25a2122c335012e0d14403805b00b200cc01881b719fe44c204bc04f03b6227404b82450b924512122c04f03b62274199809783b62224027889d006609141de8893012e35e21dec5c90cb21aa2122c1db1112013c44e854b112e016c02c824510ba072c0db8dce848b076c02783351139025e082880a809f00dc761804f0f8e1ccc0ed80971112217444b81cb03b6217434b8031006a202c19c8d00812f1f1c04b88730e561f947598f9510c1025e0278593012e1b8476887e51d663e54467409784421794399805b00b2017402f872b1efe1fb48188097011a0fbc7648810812f1cac3f28eb31f2a1fb439387330442170412281cb1151013e3e3873307da025c027800f001a004c1de865e812f0b0c2ba830303b614a444b80970ea914a6161857506061ccc2948873105a3ae40468617262d14a61a285e5058615d418187330b82164c3218fcf0a5242f4151866710d221e4908886c8f8f00cc01a87c70caa0cc477347c78b26212c40d85e50f8e1ccc2e090bd0cce19a44668033006e49bc464484b8c86191c370481b8f8e1ccc2e0859303b6222444986472256076c01980370cce49bc44a47c783b640fa39ac5e929251cce39986290d2e087a399c5930e661cd41de85c303b60b0c2ba83030f8e223c47282a3068a14a23e3c1db006200dc9cc87c71ef622423e3c033006e1794937869f0fca3acc7ca8f6711991cd632a88dd047623f40ed889305460d142948303058615d2399c59303b61ccc44988af0bca0a8c14588c88e67076c1de8735111222d42f283450e661caa39ac3bd03b6191c39a88971d9e072c3f5873b2366222a3d9d4b311c91cd62f28ed10fca3acca3246e1915e0ef445a45938b2619140ed888b068a017400881eb006e3b0c2148e2c8d33078ca4846298b9617344314623806e3b0c214891c8b270d0402e81db002207ac33486450d3a1f9475993bb1f1e10a444c455d8572237a241c3791035076e3d984830dc2076c32486450e6a238a0edc4830586076c314423b806a00dc2e8855c83b7120c2ba83030476164c0ed83410cd21b840ed846d06be43143a7459389061cd446a423b9d9e188c3f28fb10b861b840ed945910a208ec467890b11e20d0434c8f0d123908ee76787e50fda1dc42c986e11f62076c42888c728b2233429985c3006200dc9cc8f0d118a23441bc8f8907b2177411d87c68b271b840ed8ecf0fe21d6424186690682164c15b8e970ae9208e01d84f28c531b840ed8861068218a443e864510963f3c2f7887928e65164a498867074221b240bc5bb0c8a0de47ad46298e6a120e37081db104614cc32484830f66217c430866906820ae4236933125a21fdc0f08f8f1365120e41188ad0c52072c37086490a66016c02e83130906205a314c6e1006600d46b944838dc2076c0198035006e19a418286291ae2120c70a48ad920222f432788230dc2076c02d8031006e017418988a90682241c45c8f8f0ff61fdc8188f73122a15ec78b88ab2732214445649158dc2120402d805f0d1a1a4c486c6750a01241e33985851a31240641186e10c92076c76787e51d66518c4544823806e208c76188b49047212c41186e103b6240448f85c9120e2394118890d0f421ff47eb891d1e5623c47788669119d24363708031006e21449cc88f0920f208c48086e1105a00cc0188105011a33a2480c54b11c5208e01b8ec3120e233a40dced1204e3b22370c033006e1b84411926f121a24042a5890b20be239423781db10364152486c0371d86233a480c8230dc2212c471862303b60d0401b803324de2404485490783b60d042e18ed10c8e1fac34c8745123a52440f084289203076c7fa87e51d661e6a47bc29f1ebd238e01b8ec3123d21563658ff4909700dc761897690471b8401b8ec311f91e4e33985850d151b8656f86e10f26076c01b803324de233439588d520be231440b83d908de3dd42ee88d10f661724430924508a60fd23c9c037006649bc0ed8793120e1cac48a905f11c60f64237850310371e843fe94628f27016c0078037006649bc0988bab0fee1ff47b986cf0e56215482f8037006649bc3c9881b20b6208a3c9c037006649bc3c981590ca6056c42584a909c614aa425c4690c7a4154994884a90ab00dc019926f121a3dcc02d846f281a141441988f502b2056c42a834f1ebe02e47a281a08dc323245d588c915be1fe439d88f70dc221a247bc8f72876240247bc8f703960ae432591b08dc31b84395890097ef0a7c1454adf83b61f947598adf28c623225d5d46303b52b7e5d58ade97eb1b3c2954bab83b619a43f28eb306821ad256fc037006649bc3f28eb31f62076c01888cd20ae231c9cc905b118926ce214887891ef22bc47b8dd28ab3171c2ac49778f6621ca4b4c28b11a923de19988ae8d2b0f647ba4657807641f22a4c1cb0a910ef601a80370cba))) (q (q (ReplayFast.packedGroup 6 0x2a212fc1f103e601ac01283a4801b003412f48f5801a5342478c00d29a923a6006949a91cf003496648e5801a510a2aac00d0aa9238e006941091bb003489748d9801a4eda32dc00d0cb52356006900c916f003445b48d1801a3fea467c00d1d75021e0068086919b003486b48c9801a4352463c00d22512316006904e9183003482848bd801a414a45cc00d1ed922d60068f84915f00347c848ad801a3dc2455c00d1f3122a60068f68804f0034013406d801a01b2451cad705462a1244ec5eb2705226600682cb059208ac89748979eae3d64a03489583e243fc1088692912714cc32582b90fa9224631c86350c5e4f6a447d2670d51222e09d812091131924a2f48838682508a311c62323a521f60a891dc83a700fc0e948798c9251ca439c667261d21b632293c490d317349ec48678b9a4f9a431c6432215206e2f6881a822f52ec08b40b58a3202d2430c0d529910fa60a392c683ef14eca43413f875e04fa02dc3e900b506e60fb81b890bf11ec9ef485d88f65222425c0c72839210e2e3944e907f195487b48398caa4382174c65505d120ce0a781510d2520b632a91b48fd302143f4481b87c24dfa405c5cb279d201e32a9318900317b497447df8caa48323e3c15b1e01041e0838dd88f8b00341e9821b20211ece33a89328edb19348cb476b9fae4534469473388ea1cca19bc47509ee0cda3adc62b0c5e1372399c047008613dc392c67509b91b860298051036919863fa92211e2d197e82d90650fbd18a6a0787e708b6172c1f085ed0a7a14ec03892af06ee112c9cc896524c20aac7a64447801a503c3f3821b08b617b41f08d0f088e4e7406b8f1f0c5a18e431984fb1b92136a311c00d0bde3c3c33985851aa2440c4b586550aa9161e222843f0b6d15e619c831d05db195417641338986441a096c149025a04cc26980fa8ab311bc9d440138b961cd4214853b1b3e4914009941f1e6e181a05ed049018202f423380810bde4bb21cbc00d253d07960a881e523b900163788767014a00141cb438d829e42a208bc49b02a20f2c28086870d021a249658117228611ec1c644e1a61a026412c928487af00fc27684e50ed50e8623a8675206504ae05c85fb069e427205ac00d0bf619ec1d085791dee02d40f48f91209e04ac27043378ca6129a11dc15109224772119c26d04d638ca10fcd3f1a7209a46a541db88f205920c9c6750ca6527a091c00d1f0a3eda05dcdef06b2378a05bc3b906f502a63e286552835017e0c9909680bb04f4091405b846602dc0444059801a01b47fd821b0d19013e00680e5010e02a201bc5c70b12474201ac00d00864092019c16724ed00c632290692669004e2e585e908c6161c305400d866e004c32a804f03b6016c02c8033006200d401b805d00be3b9c198800d1146220c2e18221017623a411d8ffd0a66190c34d87ed26ca1d6a05dc0130caa00cc01a8ee7009e003441c83370662220c0ed88a300234df439387ed22c9003e3f6869e801b336c1eb80130caa00cc01a8ee70662076c02d805900ba017c00692190546201a006c0130caa00cc01a8ee706620f5c2ac805b001e04b402c81ad001a076c05d803100222174140821f0632172c6758cf7111e05c4677401187ae004c32a8033006a3b9c198805900b606b402e81db002207ac01882a3136621840f1828119e6358c18c81671b5115660ed8843054620fa1ebc05b19b6004c02c8655006600d477381db06620cdc02e805f07ae2004403915f24310f5e009805900b6195401980351dce06b40ed83312986003c00681650cbd0cde0098655066e013c0ed8033006200d4496889d0ab2239c3118ee7066221f441985c504420a8c046937d17f61c841eb88f5286a0cdc2ac88e70026195401980351dce0cc443e8833011a076c44e82a30c46016c02c8031035a33d2311c6230b9a087a311c1db298515662e5821f866e087a241c5a30d810fbe2da841a8027120c19b8013117a076c44480371d86161445a821f1172190c2e585cd0c0a1784455885f04420a8c98b8f7f07de3942241c3370026120c0ed8889043e1734a61885f0546397a241c01303b6222419b8035006e15ec24188b5043e1734a61885f054643a2241c035006e1562009c33703b600dc7618013113a247c325821f0b9a21f497f81cb0e4a1cec8d988d48027004c01b8ec30c46120c87688fc8907188c0ed8337043e1734314889309062172314c337043e173431490ed10d118a632392ff0396120c392873b23662322311c337043e172c32380371d86076c31487b3111d004e01b803324de194c761804f03b6016c02c80110026017402f81eb062610a41d386610c4623646d68ffc8c47017419b8671043e34642e6857b00ba076c00881eb006e3b0c370872f0c461f2c46746e180ba076c00881eb10c21f2c4d9466180ba076c00881eb085200dc7618337006a225c44588991c12087c2e6885c866f48ec02d8059036e076c327833722d2530c02f8661062e1f5c2f58c690b92506430887dd0b6d198614083368cbf00cc0188d648a97192c89e4337809e076c4518033006e197c481905f24de23a4488905b0f3e1c9c2a588c1066e220c9be88388a97013c32f890320be23a401b803324de244482d879f0e4e193c2a5892103b6228c97f91691105197e0278031006e197c474875b009e) (ReplayFast.packedGroup 6 0x2fbe299853517dd317e0de81dc98bb1974a3f802698b719748fa4c53915e112a38ec5a70e390dd601388ab06e9174e2e991d518a5315e191863e915304044544c3388920f9c1d347b78f6e30cc69081771b01315618a863e9897034462541bf837e0774629c53f0c7d30de022820d00d92a3e61b84dc845f16a41178227224d0436015810c8dcf1bf437392a28957010454744a7808a01b200cc4ab094e00640364c518d82148a627cc4f019e032c6734c4f99f6031c6954c4d83b20bb2437c21304320bb21e6c3cd06d2470a432c86f10ca302443f4c4b819234aa624c0e90249311e2e593388f7b1ef47674c458fb2463c8eb4c43805e4282620c0d5036d1ba61db83670dd130fe2d285b1083530f616d81e48deb108c93c86f5027d0b7632a82dd0c7d30e661c8e4303fe386261cc201040a384261bc19509ad30d623681268a8b15146b34c338f6e05d40b98d1c800309ac00047d19b6e1f446974c31831a46420dacf11036a05543474bf58d7e064436047819a86108c7294097812e341a30ccbf50bb50dfe1bf80268bcf170c11083db0bce18643c0879f0fda408c30d8ece8c33189430c9238985f04c40d04c2d88de4234a0645558ca21552615c00d21d5309e3269170809f19cc027439782a6038c1cb41238c76048a612d1391e9e45e213ac243238209d2611d1171f2913d623a84f50951075e0de81d68dbb16c42d5844a8927124c288439988464a0c37a83988aa3037c1e492a8850b06ec1428045079a15444b586dd115a4a2a610c0e9256930660aa850097f715740264b638bf65082558c1c303dd2abe0f1900e955b01a408984a6954b19a4332866716c52a7e0d081a50172147a54cc1671ad12a3e06b806c9513344c6e181671af529e627b84750cea1d84944942509ba1464a3a46159f1e2f222f8c6150356069406a806c8b0717c42c14a6ba276056c9ad87a294bf39dc9cb8e7a93db347c90e495b8292506a43bc5e51d9506fe0df81dc90eb193c438c6ab0b47418c28744518b4e168c020804708a1210e9378297074120b6324864d165d1e5e1a484268eeb19d4a1247518cea4e7c34542fb8cd20bea38ac5bf0ea1160e33985831ec118a628f8e948ac701ac0338500851b0a3482485b68a6317747ba44478caa0b0c19992dc809b01345524425888e18a49f1430b8ffa1b3c776404d92b60c2c19d84251562001c3fb86cb0bb61e842988a99009a2a7c82d8fe11512165434f905f155d14c6185833b084a2ac44ad804d21ce2a7a215c5db0f424152194c64d1f810c2e53c830b14d60c142128ab106822fec552430b85861094558830b155e0ccc7848329105a0564758888315110c2e4ad8aa5084a2ac4185804d153d10962158679084a17e452f442b953e109452f842b0ef227b2215c42514be29e419f842b02b245ea212c7d7084a146c38a442593da14c42128a8e8a6329e475b8562884b2a94212895a89e319149e5430b8eea1fdc365869f0b2216547ba404d94f2210c3ba87fd0d9e14b429583bb0ffe1d64257887110ea1b4c5fd8361155e0c2418580d1009a19d43cb853109e1210e1a08a788eeb518c53c47158ac629e232dc52d0f621a7a2b1c33d0ce2360c2b1835313d9158e54f842b02b6256a215c11f08de05e438a8f730a0910960ad8d1b0f3e1e8c3ba8fe70e3210942158e0d14bd1096229845515120a044218fc7067649142bd817b155a109421185630cda29e2298c46d0a620ccc5358a79068219a415c8305230e4ea48ce8737151e14d43a08aad292207847c645318cb629ac53c8105090219a415c830523de46742988c1d193e49a49af465b88da21dc32a865b0586231c19d8159024e2a9260ac0610625304619f82b908de047c3ea874322b9303e2f093b0842307ac10782110d19303642889b68f571d8c3d5488387b2220a605c217043a0bb2604c5c11d5e416a253d3f9094d301e21a851e980b17242f5860a849b037c1268c03a50a4b3a5fec0d523452fee1af8eb5000d2fe61a08e8d28c52eae19691f90c760b2c46e45978b32165c9e646e9a54a0fc43744adf8a72194431f41279cce176a051d3b50bb5001e2ed86b50d6e1e848b040039d6a3baa000c1f9000e1bbc05180010006049a4d9c15109364a9a097c18b025d25de0c88fee8f37084c17447578cd2176c3d0846d0a0616642ce86b328521fda2edcecd0ffa1adc3ab85db0ffa178c35a8f050cce25da3abc5db0ffa3e3c7828b748bb750b43cd89b30d4a1ff43ab86b50d6e18842cc85db0a063ec43d3942a809f193c2c28d9f248a4d84815868b079e055c02749b3a4761e6e3fe87ef13662b7c3cd8fab0d6a1adc30b85910d3625da3cdc7fd0f352b7e3fe8f04896719cc39a858507261a2c27184b293671ff478287fd0d6e1ff43f785911366456435a49b38ffa3e3c5ba497796ca3c345a7491f8ce616146cf891f1a3125a619a85ed07c2116ca0787e704360ad403280d712ca2464687844b1b164bbc18d8f20925b48ec28844618bd217242db40b188c202c2490cee12531247e10d820d1c35247632c84a88adb15b4787491987c2259406b88ef089524562e287270ee2023477d4911867e0d82485c09b013a006c8aa49078ce21a3a481c341275124062e291728dbf11b436f8850891711b424548fd8c8e46ca0afc0ed02e6057a054c1490312)) (q (ReplayFast.packedGroup 6 0x186ca1683330a1e1f9c39e8b15199a2d1239ec5c91b3e50b428783350e7a23ec0ea8b55152e2f2465f83db0bde32c4573473d8e7a33bc5ac461b89ee186c4818bcb03aa2e8c5aa8f0d1ebe3e1c59a490389ee2c0c4818b449607518c3fb86cb0682176c3d084f71ea62e94481c5190fce1434755461b89ee186c461ccd117951ef63238b1e8c3713dc2718cd10e7a2d6a16ac0b109ee19d4271861b0b9250b419983350a1e367c7f287e705aa1ef45da8b4917662c6454685350cca11b43248fa08f7b17246cf87bd19de2d323dec46d0cd2332216ac5c91fca4e5423688510f3a1d8c39d87b116d2264c5818a770c920b523d8c6691205186e05884e30c361ef43d888c30c8a1a743f587e50ec63acc5ba846d090d2dd61bb8ec319ce3c347af939b166b0d047ca8f8f15e5230e5b58bb7173219a41a08f0d1ebe11b41ec8be915ea14d40f192d116560cc455485c519611ec627b80b10c361ef428687b1228e1f9475990ed1d56518c28c8b348f63138c3d885191d551ef627187e719ee1ef45da8b49176e1774332834128a11ef63d891470fca3acca318fd716991ec65a7873d8682186230dc0b10bc6186c39e8cd116d6509c5cc473d8c3602c42718cd120723bc43348b408c3702c467b8cd11de219a43328b7488a30ae486340b189f613dc33a80b1120a2f345ae845117a61724a168333066a143c7f28b2115361f9c65f8bcf05720c145d385ef0a960f6c575946b0e79114627b8b5d09c611445d38f0d1ebe1f9c5e88aeb171a19b419e81e307b217048b28cb10fd62a6c3a28331206e2c82228c4891536170c22890b9171a186c85a448986622c8429587b1221d11461ed89051fea179c3f28aeb1f62442447140b189ee19d424480b10b9250b419983350a1e367c7f287e7105a2fbc5dd8b5115262c6c4618bbc816312240588bed17722db42368f0d1ebe1f9c5f58af7173614d4336833d03c60f642e092d11962535c59640b1891213ec27b84f90a2211442e683310f7a14643f385ed016232ec30647bd977e26dc5a88b1b05720c148c1445189f619d427c83391c1620e423487bd170217b432a80b119761834346845119b11ef627185cb0fce2efc5498645228e1ef43f584530ec6121c1bb933f0c21122627d84f70cea138c66b85c9285a0ccc19a850f1fca1222461c46d0cda3e82244c5c91b3e33ec416846d10a20f6c3cf879d0ec612244618105222a266a461c8c3165e29b465f946b0bde2afa66bc4f709c633d41988cd7105a11b4428879d0f421d8c3f78489228e52a267dc9db06522cc267bc5cb1b3d33d619c8e0b19e906a60d48319034533d627b8cf38a223aaa66bcec306ee33cc3228cd699e72ccc3268cd699e3199484f8fd6997f172465f4cc9999214aa657c5dd195d33be76c8fd699d70fec3084ce99ec63f5a673cb7d06f22eca672c5cb275902c605885a70f7d32ee65d892f11d12e065df90ed1701107e20f861099bf2e6c2e0869b0fd61d8c243837706f23b0c5f34cd9861e01b266bc46d203a214266ad4a710a133467bb8f790d391da63b48456999f0d1c30c4ccd860a2fe2664d0c50f4d331e1a08756998b1fdc0034a1fa1da287c43c8a26998728ac2c98a52998304145354cbfa80a184423288e885ab04140e584890c4e0b5265ec5bb009932ee2c4858f0af623a47fe902d11d5328618a81a084ff411413f49218352069c23f84bd194108ce02082328513356474f8ea50846248213ec27d051216da65ccfd714310ebe71b826904da34f21cdc7050fb10e661d88398812f025c6ba421186ce0ebc1cd41c38386084265bcdf30dea37e2654cd291b1a05c46d948998fb2001438346238c762262162d0ff058902c62f680b0809f1724027438d808a188a079c0f3071931261a291ce90bf04e48fe41db83b632a2230c13918910f8e29d846087030f8c1c0423b8c6a08ea1f3c3e710bd32d6034949c99630cf4a404caf8cca3dba2ecd2850bb132ae3348978834f068426181a6993335fc64c8e6e924334546be8d591b4624843ec40bb8176377212fc56f04bd32a62d885ab0899328e1e283a499430c7447a863e993f194c3464c99859e3892373c0cf0dcd17662ec8f12992f16d40e288ae992b3a5473783591cb9324e7498e6d06b2396a62ed1bb24c64a4c7a683e1227d0b168e981f3058a0ba262dc0cb01a2350a62bc28d085d00c61ec8030987b054461e41d783ae16da0e7cc5b039e317235dc6bb18ad22a66f18d9505ea375a2ecc5d9049e16da03bc041240a01dc454441d8bb21074648c4950835323e0b38d089917059c68542298bb208a41304c899a6236e40b88d928d7b1af42db4c8781ba0162642cdbb1b2a05cc6f74c83887e523a640c09904ba4a1263fc64720d531ce12a93408467035c02c421f8466087c6398e4a98fb20e46304c7b9b1e05dc6964001827600021f7c5a907dd0dfea56837e81130f94044437f8b4a16c420b4375915a0dfc1ba4c77846e009a63ace6106b2391a639c26f1c4d319e07e8c66915318ec31c88a898db015c029850080030bd400046dd82a2473212bc2c505d9092612b82488957086c25542338466087a0edc8150db901e603c81da9563083455842658b4a16cc1324c3d987a4a22125c24b04b216da633c35302c931764558c5c98c30544841441d8bb21072061c0830185) (q (ReplayFast.packedGroup 6 0x63428f85110bda2ecc64d876495334ef454c4bd598262e042e68107031a13fc27e86530a3e17b45ea8513194a1d946318c611e5a19f4a4a4ca59c7617b42e68ca519c23a3c8d54c9b84aa1f9c631948a97ab13f427f8c9b0fcd24262f782ab263d21de5c7937d15d91ebe994800d153e18dc90342b1866a467a083cc1302b2041c4e9882b138623d428f82b1137651644e8923b285a0c7c977850e856313fc27e8af319dd073e0ac9134820f304c0ac810718da147c2f682b1005a2f340e78aab184a1ebc5f642b1831a304c0cd810718da147c2f688f505621ebe91d942d0b92143c18f8f28856305642888deb06822dac6798b5e839f23d40b085ed0b9a188c79683730d065252083c15910ee2f6c237810720be2e6c28287a3248e1c4c0d98aaa820f21dc5ed846f02b22fb428287a10fde041c7fa8aaa820f304c43b8bdb08de056428287a10fde2fb428f891b09fa13fc0cd818d05621cac3f38be70a2600dc2c4810702c2058c3d781ce9167186c9908d0890ef13f427f8c1302b222cca16905f092a147c76185ed009e491c8ab8af312122e3c54e8aed17aa2c8c1ec887695e73d7c09580450971242633389250f421ff49dd8fd715e522ce609851f031a22cc4848e0499e7199c7e293f10b2244da484c5130e7a4be43f348b39826147c27e84ff02b206345c08cf311660ac43338908916733cc1588917224222ca679c7e7217d33be9e8896e99c3037465288e90562503c9a04ca59f9a492a64dcfcd05612a666d88a9919f132462ee89ce98270634703494b892e3a0a0c6c18d0bb31a243b789730c25116631e8ce0831b05bc2ec818d0322060c0c48973069e387c3b791df00c6014477c844d1242252c0fb84590b92304c61dc67d0c2511662898ea31aae39ac6d08d131cb20814000813b0052116471e8e9d03d6009494a4c138ca646248b386a718c20c5424688bc83ef32946098c9b187600040fb494b9296172c648400181920002674c26d04de38a22ecc973192a0a048ef89730bb2147c91d873d18ea39ca640c4cd1f8517663b78ce9050225cc0c2851f1c3e477c77c85d90d4a1efa2ecc4950a260f8420e83ef26e9105620a8c810139105620a85d899d325cc6494c2d872a30b214dc0c70535339e2e491a498e318b431c8c7100e130fe0388377187d3386466832e999f06f4a554c3387924cea226c44d199e4c0a2d6c5a70b5a183a226c5ed089a4c0c2c28c3299bf05d46da4cd98d0a4af2445c2f31115335e4e889d3138651644dd4ccf878e112263dcc7b1bd5332634a8b9899874e1434d438f87220e3c035927489c303942704cbf81be32fc98644e189c2092c65fd0d3081932f63338669132132ee06f91c6995f2c842728b2898ef170c65e4be98cce19a45af4bcf855645025dec31119b12eee474868a976b1194231806c85df01a48de41cd839a0bba5d9c22b0b9a188c5d5819b21c52e967bb921497034d3c0cd90d896eb416c3d085da96b7485c4e64b599a5e05dc6c84b198b9a3e4a490c5a70b5a1842461c5ed08b62c643f3473d8a22144c24a939886eb371468b81671afd025604a83748cb71034308461b973602345554107820e377a080c101290631dc19740bd81b202f22c0c5eb263d107e7508ead0ac23902119c2970b0215aa0d3c3d3079e184a058c5cb083d0166058805900a2355202cc1a7046613e427b80b125b216ac2d885a50c5a13ec33a850f197e259402c423389ee14440d3cce1016302c427b86751186193c4b981a7285a143c490873d2075069e05888c312e619d432784fb09f208cc30d865b034d2cd629285111c012c66973844a94830d1c25ed45d095a16643fb86b6834f06a40d384bd18a928a61a38dec93eb0b2c18d88dc92434bbc7e6831b1181230e05884f710ab25cc3d8c5111c09069e0d389208c3713ec33a84f90466186c0d3c1a7063a37da30dc4fb0cea13e4119892080ff0d1403f44b9855a0abc03642b185620acc03640b189ee19d4058861b0bd6360c3eb8777252e3adc7068315063212e42618df70d06193c30994052416419c2868847149e287c51e461b816219d430d864f0e7b360c7df865b862a37da30dc0b109ee19d42f58d830fae1ddc94b8eb71c1a0c5418c84b909861a0c3068613280a173490590670a1a211c30d8a4313ea279c2f38a2e8c37287c6618a3889133dcc3658f52890f170422a865a816302c427d84f70912121c58c84f70c362f2c4618ba31e1a1f9c5e48ce91709186e2718ccf09ee290c6688a2f1e1a1f9c5208ce91441121e27b80b1163213dc27d80b109121cf424383470c361ec4256945d0fee166499147b1976e3c343f38be91732177433290808c3702c427b84fb09121cf4243834707b6517423687b116d5121e23684e3149e186c5198645228e1f9c3f58a250ec6121c1bb83791d86292a39ec4e3199e13dc16a8f0d0fce1cf486190ed0cca28a239eca57195e28aa244c4e30e7a24145e6848917a650b419a850f03622a6c3f38cbf0a4a17bc6ed82a315d51226244852b153621543d4473d8e7a2c66a16850f03621f9c81d4b038d12184a39ec4e308da1cf45f6864516062ee43f38cde96071914236902310da1e742dd876317ce121c481c3771d851cf627193951fc62efc3f38ef31741186e6688a4e85ab149467940b189f613dc27180b105aa) (ReplayFast.packedGroup 6 0x20e00880830586274c4e18667032e25640d387e51d664fc49dd8159265225ba0d3cff513a1065e00880831386274c0cb8331039e224c0d341cf839e4d3a041c01113a2020c4c141e98c6e1a3a041c6470022274c90a89c2802300440f485d512ce020c0f4801117b6246c0838b2d0482180c471905f179a193c3948793177250345f5879d0a6a19ac2288b6c8c072cb419a822b1d620cb45e6919b16da0adc0828c1d0cde1a0a120c08303d22cb4008802d04822f34916923b020a0c7c97793aa848307a482f801083d300440418bdb03d22aac35682c30c0e4ca457b822105462fb412091790e56180c5e6424197da170c3f687e520621c9c7d882430482503404581c717724e6401b837717ce190c9ae857b281d181e0418bdb002207a42378bed155605646128505179a1e8490b86068d5b020c5f681e91556170c596912316da2f6c2378bed165a191c33782b92249186e33792e283d3020c5f68011005a2f6c0f48b2d269e16e40ac8be70b76190c34d87e51f6225c4a0683d5177217b47b241e981062fb45ed864708de2db433782b9224a443a008c08317360f640838bdb002207a4555861b0d5a17142e4802d1236193c3c98beb16da32c457b823104a20d3c2f793a329064f0446e851f17720eac1ca8d108d5b2e6c0ac846f28f64d1a0f4d2470023020c5cd8bdb17da07a4555846f0d5a0b0c3b9932900222bda3b9cbed173605649a387a10fde4592356c51317360ce44598aab17da2cb419c947926da1fb457b85918e4e4df20f4c51303d2020c5ed8b9b17da31fc5964563801a0d3ca2982a711c50bc6a4188dc832f144c0f440838106455c2c8808317d20b0c0cb82f1001a08c4a29932925de0f540ac85630ee62f622b1ccf30ac50bc635682f10f5e15d457a47af8b861a7ca1987e4832f2fa486c8b81269e0cec0ac81970d6a343c3fb8f730da62f649a68bb68d5b2aa452e85e51f891646041915701062fa4161851303d2164499481590d5a2f6454e8fb51fe91ab6356891f0b36178c9f88cf30e422e643d78bb68d5b33cc554459185e250cc35687e50b22179434f8af485e32f6454e938715d907a686c934f0662060c6f24083820e020c0f482f1001a08c4128834f28a64bbc1ea82a70a3e238c0ac8773285a142c1ff8bc102323a6a3b9c46f0a121e843fe905728c62d22178c08303d2491c17887298b92193c91d877312d10bc69d282f110ee1ca45914877a74a1ca457682a305162d7a394d3a51eea50cc1ed874f15ba16861a28eea85e32a74a4b8a8c83d3020c2e4896d0b4200342f7937b0b920d3c00693a3054e0944118887716460bc468b851f1ebe04ac46e829f03d21ca243bc5c9001a4e8c1ea866708de3dd486285030b36178c39087a10ffa518c53b88771ebe0a7c9aa8b3a90ef147c7dd8b7c8e532d7c5eb85dd0515168656c8a9d171e2bb443b82210b8a0f642f283450e5216847624ad98cce11bc57987f71ee641545878a8715b23ae41828b3a95e7518c9dd8ac8953f179434a496da48e020a391c3051d71020e041833912da1c8c449c00d04a20d3ca298f09054e22b2391c0830e462a7c5ec8b2b15ea199c4498eb892db020c19c851312da4db47408fdf1bc9224e1828b6a8107020c1158af3153e2f645958af50cce4eec2f2834508de1fdc7ba93a907aa2edc58c853916d6224c5f24af38b9a08ac0068251069e17bc15592f327e6410c45681bb0cb6098254fca9915da1b4c8a44a998cce50cc3f2869f0b223f12041c08312db25b45ec8af50cce1794356496d92da2a643f240838b9a08ac006834f05564bcc9978ff927e6020c949836b04c23b0c7a34a999d663ec4a198b8f15da3fac9dd496da2ca443c587482b870e20aa391caa9153a1c8c534491f8cce1ab2415c65d12d91f863fc87f7275e431a3dec3e118551ebe47b93548e47191c90a46ad9f8a3322341c305233919469be872312e9180e90b8be68ac733445d444158c8a1ef2200c6730ca2483a03ec09d1e2632fc8fd84010b9601f420b41a78bca25ba0c6c23127c9041e66d8c13020e069c41584150c9e063491d942d0b92455c48f8602831b069c20a89d31386199c0838c13031a138c82f851f134217b423783d9009e140c4e7879d0f4217743c487fd1f924eec359811d12de0cec54f44ab8a161a544d04415834e2f5466b41a7834e50b425586ad0d06158c77c81a7005a304c91d851f0a1e17b43f383e108b64bbc20a804f056a2d8c47783ee8d5b491c0d346838956069c3278107031a13fc3418aab285a2f6c2858b9b08de41543cf872726fa2bdc1a787ae8d0712ac0d3810718261ab45ed850b173611bc82a87a30eb22e041588b2d16da0cec77446078fde1cac5f344ab820e304c0d3864f247650b42e49157123e12ac63686038a1e172447189690a3d12ae0d3942d22ae347c92385c92476193c0838c13031a13fc27e850b091a147c2f68af32782361c30184ab0c1652543038317153112ae33e84ab0d06481c65046038bda1efc308860d086223a430183172541069e083818d17662f5477c85630a221f843b281510a02045412882b5034d1f860838bb317aa14442b18ef918da304c04e8f130b96238c00e81eb08521f8440d851e97ab2f540c68e0497ab13f427f8c130a26147c39e8ce10fcd2ece6098b8117aa468477c8c6d020e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc1fa8bd3281a1e7490b8bf10c422de20dfc137001a00440df8ba120b63ec499787a71dda2efa0dfc137001a00440169203177e22342298908826f003409b81bf05362a64588905b0f421ff4a318b06837f04dc0068b270da606fa14dca990cce0034008813708de43143d3852b0a5a0eec27494490cce11bc862874f07da2c1c45d88bf06822fe4184836101a240020dfd463160104de00681bf06720c2c28980831bca10848ca8d091bca32cc6668e81031e3f7c0c58d471b7e366c647829b1aee04dc09d813d022639849658e7c861700340df8339199a0c2c88786470fca3ec490a8a751ed631240ac936d158d0c2e0068ccd16ca00340df8339199a199c53e846f218a1d3c2d08893159d06fe006801106d6333418581bf265e2ce45b28ac70bca29720dfcccd037d0c2e006836b199a0c2c9978a9916822a7c567430b801a0c2a1b5c00d199a2a341b58b6519a22d1a1b5ca8d199a0c2e54c9449169d06fe59c8b47090e2d92041c51f1d010036008800d01062ca4237804f248e2cc453681bf1626197c341947d16362afc0ac8f5f02562ac499441bf9652013c598866b248e50b456c850b163632bc6164083801a020c2e4864f285a013c9238be115460c2c2858b9707b21944578834f0d5a08c41a7825115460234489802d28fa056499494830c6e18f446e8fe50a3e2f7c0df81cb1a050c2ea1692470a1e2f1456c8bb110a21e7439d882685e30a8c153c221048719b4153411980a22eb2041d24701061724006804f0232090c2f682f120b61e7c3d18fb10e4e1d643d3852d08a6184414f8363060a1dca178cb9f15162b6c9bc866b04422d0c153c5e10c49090e28f8e07232a345c4948e5d26f20234a1b8a9282330034a168083248e013c327802d0b9209441a7823127460a9c1ea8903023204ac46e9103290600dc0ac8bef048611bc281947d0f3a2fec53f424395162d0c5ce846f0c963e8208cc02d27460d3c35685ef0a1e147c1a782511c0e329c1ba816325ea06041b584771eba25cc2544083801a50b4923804f0a162b64237811901061db43bf87871f621cfc8c3902316a10466006924715b2147ca16850b005a17241289453069e17bc1b981190e420fec15381230c1629dc8258cd91931020e5758ba716ba2f4403fc2b9060a020a006c5c900fe0eac006824311622c3455e83d90bca0d1435b90350bb61fec22a87a10e4e2c5c283937d02b2299c19a822b1755090e333800d00fe0eac2e4804f248e296c12185ed28c62a043fb8ab71ee6416a006c07f075617240068251069e08c49d18a610d5a0a9c1858b0d05e2299a185c34f0b920eac530807f009e0c2c7af8531053e518c1a08edc8617147c74a834115fa0c2c57f43ab80fe0eaca16804f248e1ca428583ff162e2c74a528b2487ff199c1ff834515763bc455c43ff8cce439c2ac8b14875700341289453069e17bc37682a70a3e238c7cf83aa80ff0ffc66686950f561724027924700fe2a5428f85ed158e2a945404a959c0e465468b808d14e901fe56b8b93114601fa3d5c00d04a20d3c3d54a618bde172419a8bce8f5717249d182a7046217bc92393c1167229d4178c08d28fa345c0ac82f10a3d1a5666683ff0f56090e33385c9009e491c52d85ed15022b0423786950bba090c5304a81868a4eec3fe87ff0d9e1d64a154a5b8a3e381c8ca8d1715020c2c0468a9f14b52a06a248ad315022bb45bf47ab8b9200349d183d5199a0ffc02792470a6250e43d54531869e00349d182a707aa08c412888dd290605642988f750bba51f453d45318a622cfa3d5c5c9009e00349d183d5199a3dd42ee8b4c86170c2c82b43ff87fe3334923942d009e1ca4285851f1c0e48c46bf81050f562a545728bc315db0a8c03f47ab8cce11bc3d5833b27522d123d5d46d1d290ffe666800d04a2514c1a785ef0dda147c15388e3075750b402787210a160ffc1d58e0712e6046474d8ea117fe3aa4a468b528e431724675942c8ddb17543de459b8cd61bb21fac76d09ca1eaa027c5e9009d090e04685c5218a0fd4386872108a61fdc30886b1053e166c1214add9fba066c8364ad9a81e163c22d85cb248a17b43f3891907c230ac15a4aa98bda0f8491d87e304921f9a546c5cb08b63f342f6822b1f1623d461f8bab04aa1f9a53bc5c726212976a1e8fc48d5b4c848ca86ac9167191c45987e51f6211bc52e906b1fc2170c2ce861b1685297655a8c7f151525b67cb860a923f1d9418c8dea8ca3171429a82210bc2194248dc5350bc25022481c66b0cde2dda312c1e3067a0ae4182931c8c4319bc2ae461f84420f6c30f86210c4a3b049f5461f87b6408c9d4879f0c3e36ba459ced128f22a2a43bc33d0bc225d2415cb5110530cf47744827a30e2d9a3d7c90315f11dce53f8ad126fa2d0a341c68320a91c7690b8b2e8d5b026c04e8f4d003601846174683a7264df2328d22326f912ae32a84aa8c0f489c90386038c6a12a2255cbbd0d1d11460a492068023336c00842bd867a1942120d05f071624720e7c2ab1ff24fcc97992931e1e1c720cbc65d1dc5041e2e8882a810719bc0f1833d1fd23d5a008c0110106041c8ab8982820f020c00888291386209c4e9810702de11bc0cb89bb0c9e19343c989cf0a6a17746788f75226a0aec15e81a787be0f7400541978cb250b425587931921) (ReplayFast.packedGroup 6 0x361c0fb80590c6616ac18c828f0d82148c199800c851f02546c3831903ee016431985ab0d821cf428f40958a7614f40fb8059288202cc29f924f0de6005400d87e3012902ce059825b8b56169430540b399c607dc1e980b302a2076c0fb86890b4a1a546f8828e83b7140424b8c62816707dc34485ab0c7616940ed800d05da02cc30841db83ee18cc2d581db18b2361c02c831918a1076e0fb88150d1218e42d281db09861a546f887cd04b614441bf41db83ee148429181db1c1a498a12dc1f707a618cc2d585a50c5a492c643861083ef07dc634852f18d218cc316825b0d22400c0708cac84b718cc316868f18d2400c032805111e107de2d585b30c7631a4312825b0e420e140d8816f001a05fc0c1818105da2fcc14e80b303ed1c8663485ab0b4a400c032805101c60384478860e84b752fc312825b18d231c403883770b62169480189630a1e2a2212dcc690c7614e429f80db20060e140d8825b001918966348fdf18d21c8431986390c7618b40d8818b0c491c8663486330c5a4ecc347425b98160bb479c825b03b107fe0ff81f918d51c769a8868e8d7b00340d646ad802e014c08a46878b921aa232dd1c51e81150e2a194b1009918960d88119031e22f230dc5ef211d095e8e9825703d5134e383805c887f10fc2f6843925ce1842265c4d3099620e2301d18f10bd161e2f584f58b9633ac2db44df8bd6196a250c3250d79046e08d84a12105030e2db85870185127617a8dd488631a9426f440b8bda16dc2188610845b007400a801b045a23720efd05f03bd085e20590ae83bf196484c90b2812b144c04a851083434e641f088ef1185058628881610a2506663158602832b144463891fa82c34e6424f9356801b186c4918e070c3600340d08f25030a058424e864f09ea016424e942d001a19d424e864f0d16077c30481a1042e003430d81bf25ae06640c28c4f093a193c33a868b1a9e014c47a8f2502c213d418e8f21032a12bc0b7862483bf00340d0861b1e4a05840c28217093a193c27a86a50cea1a2c6a7805302c623d489988c5063a0c7c0cc819b03bd18966fa8d6f1a66365485888991bf1077e31e81de89eb168c6f2449d8342085c0c283391bd106860d0800d0c361c744918da683bf013c7f2889503be0712208c49d18f9068630d93b3001a186c0d0805909ee1a1c43884f48343003428c86ad0c9e19d4345861b1a9e08741ff8217037e02748318f4d03420c5439084c920f6104437984af02de18946fe47218cea1f34a3a863e8e3b35140a78a790325085e56e800d0e3a061430d8f250f6205860b0821724dd14c623a85308e3b186c4918add0d591bd623a905f24de0f343e646ad801a186c35687b11b4e381423a865309ee45fc28946b78326161433a847524de13dc9fa46ad9a8a053c6a781928cbb2d7419e8aea8c37186c32e800c8d2b19d432791670cbf0164347465d8cea193c6f8868f00b221c2328c34f0c7b08c4781461b8c36003432881291e8a18f20f4c63103d1195e92983268ca3003430d86511be2215471746518c36003433a865112e63f7c0c8865d0d1d186e00686750cae194432f80590c361a3c0bf81890cb9197e0068df12945197631893768caf00346f885110ca206446494651801a18f66f887b089eb14446f243f588ea0f0c1e484d70c5613d21c3c3870cba12a209dc13b07e916862d08e548c4b36ec65b8d32875f0ebc7278e2b04de350a30dc0591c5d16867298d431ca21bd46de45958b523d52262c0dd0989128e26e8297094514c6329917e898b07249a241ed8ade07b2260c4c118c112ee11593c6890f037c601447788ea1372000cd571b4238f472c80011cd5100e315862f09b50ffe094831287eb0bcc32b43ab898a12ea1bacd2d1baa363c6ef80011bb10dce0f981f1003a018c05f436b868219a480d922e86172d541a08bcc841f083c7a4421789ee11d433a8a8f02c6233a006ccdb0019072606e81c923f5075e297814d1e8a18420dfc063182904de90f82170ba2075a016c5eb0b9637942a2840308224a149278fc70c22163c4b2824b056900360068011026e06fc5998b29061600b458d9093164250c42dd871c805b003409b81bf16520c2c1f08b33005a2a34a298a6d157e3e9c19e8b0886172ccc6048b12837f04dc0df800d00222f8c88787f10eb20dac5cb87e51f62244c1b98bb11a360564471830a86e704dc0df800d00222f8c88787f10eb20dac5cb85cb0f7a0c2a1b5cbe3090e2ec45b3830510520d8c47b8af086172bc44148b66853718843ce41bf801a04dc0df836b0a260c2c14d8e811bca06447ef919f11650a6e88787e51f6200b419c822b06e60a6c58c430b801a04dc0df910f06d61f947d8830b11650dae0088137037e443c3f28fb10fda1c9c1fa836b112611bca068fe10b3e16542ce861b16ba2d445688a8d242e29fc5b982a31fa10dae0068137037e0ce41b58a8d06e7443c3f887590fca3ec4a06882b15c50dae0068339026e06fc88787e51f620c2e01692f305370f547f041bf801a004409b81bf05362e84289905b1d0237943d18fdf03221d649a5836a85370fd45e9802d05362efc546889325de485c55a8afb18be2fc415181cb1c1e371c69a80e1031906fe09b800d00220ce40df830b1742416c3d1875906d72de499b8ee886170a6c5468bbe8537)) (q (ReplayFast.packedGroup 6 0x28f405a8ae70bca23ec008841517962d54199866906921acc3fb8f730aae236433d81590fbe1dfc8e984691f1a14241ed8ba28aaf0c2c51e8011082a2f2c05a8ae716aa0d242f286690d661fec398833311f62f2416283d3152e4d3c2ab816305ad10561858a3d16aa19a44dd800d016a2b9c20a8a970b722f1c3219198882b02d45738b550cd24e1a0eac1d508290c2e18589ba882b105434d430b8616056ca1680b515ce17940ea8f0717950c2e287851102b602d418587f71ee6346c5d185398f5608ac394430b816a2b9c1a68f8f009e2f2205ac9bb016a2c7c1858bcb082a003451e823103aa056c891880d0fca2e147d887ab1a362e8a185c0b51376003451e8e0d179a08c40d88347285a143c29c87ab0a4902d68ab89bb0b622f345e581d511f62a64668869f17822e8c3f28fb11d664c5451e80b5061618522d8cbcb058619540ea938f22ea19c40ac888d08d2190434f45978b2e16c24adc00d137524661ab832a91c3191c34e834b23010a9e4708b97054e383456b48e1933e23840068919150a24ce5c090d9269e060c703491991c22e3c499899f000e003448c87f692670d0459c48e1944623845428b39229a33343fb8b0d12331b2c7fa91571729000e1a38003229523860d886af0a46379c1988b39199a2c32451c183269d0a9e45182a71729228e66d8a2305022ce419d88e111ca2e443eb86710bd6190ca3b8a8511462c342bb8fa30e55228e2e68655269e03f431c42a784ce013c5c98b3922ae491c5868a8511460a9a489c6750ca611d4319490388ea19d427b83370c66137416d876091eb046447a490185b218ca47bc8f5001a06440c2911291eb48ec203c5131bc90fe620383f90b6d00160658423000923c61018e1c86db0db456f461f8bc6187a13ec27d0c2123be2e6863a91c714cc325821491bb04741b5488f92121a3e3d890491ff1132e096868e85af19d4462877e84ef0b5c77f41b382b64d243d18713036609da109c3352602175c115906d191a223c031821328c109de13b8a6c8523419c148828c807b00f426544a1807a1282116c03d0459121e01e848689eb00f427a4587807a161a26fc03d09bd068601e81a0823700f408d40c3807a030a205c03d081504de01e8136805b00f401643ab807a0eaa0e4c03d0391131601e84c4882300f420844c1807a1302228c03d08a1181e01e860680fb00f403e41cf807a073a468c03d19cd233e01e8cd885bb00f416e44e1807a13820e6c03d0399230e01e88c2849700f412548bf807a32fa45ec03d163122ee01e8c3c916700f44fa48b1807a315213ec03d04f9223601e913290fb00f462b4249807a0922438c03d1905215601e9206907300f4633482b807a3182054c03d01510a3601e828c850b00f4142424d807a0932096c03d025920a601e90ea904f00f4a2940bd807a02f240ac03d277d08ee01e823a83cb00f40f247b3807a1eca403c03d10f9200601e948a8fd300f4a0d47e3807a428a3f0c03d11b91f3601e935e8f8f00f49d14085807a02123e2c03d25c91ef601e92028f6300f497947ab807a4bba3c3c03d10011dfe01e88388ee700f49424433807a10ca07ec03d01f91db601e928c8ea300f46fd474f807a24ca07dc03d01f51cf601e92048e4300f48f146df807a47ea247c03d091d103601e840c885f00f421746bb807a3d0a346c03d1e4118fe01e8df68c7700f47964639807a1fa22dbc03d0b6d18ce01e863e8c5b19d4255462582b6346a311c03d0ca637c44ad87748c1f51244e4450182b614022e9c5cb248916ce0ad8347215916c63f08efc8b570d14909443f807a17b42d485b5087d16962d485af0c1515662f793fe8a870234480443f887e112a29fc03d0d7514f64d2898d0d3225ea29dc5c70c1d14e60ad90f48a03346c88287c68987518c65c4497a23e1dd20a7c03d029e42ac66c445d807a20e4841441b8bf2109a13fce8b007a035c13f42e5807a19fc17244038aba275a12cc25926810fd601e868502590f5e2f28f4a87a70cf44ba43b7a7c2201a1cec3cf07e9061e27c8186870b1734311437f8cce240a147c3f918650a1e1238cce84c3172c4b4425b87620f5a10ac66f1821076e22e8918832b191436f418788061d420a8c66b0ab104365c38fcf1711025607283cf11a101c60c3911e807b00f408c8c68807b31a4038876f007901c6a5f8c69201600f60388c6912e600f40388c6904b602542d9863b0a72169429f91df1a6a098c0ec82e903b501c601e8cb3007a48ec634807106ee16ac2d885b30b4a144c20d9251032900f6634810d0ede00f2086c6330c5a0434346810d007a0854634897323be0982086c03d18d216ac2d287c50c2100f663486330c5a00f40718c1718d200f41cb94be807b18cc316868f18d240141ce86330c5a1a3c0a88c69012a14ec29f88f11bfe00f4a6982cd05c20b7c914810c84b71a2412d42618b661694130807106ee14e42a1421580e20ddc31986390a7218b410a82df0ba5099629083530a3d07fe143881883ef067485241db84ca01c41bb85b10b4a106c29c8c0118de268c4bd81cb12a1054603883b70772332a086c07106ee337479a8cd3193a30a40a080d103fe0432059c00d0361025605980950ede07da059c09503ee25cc656409598b207dc04a815101660f3c02c81da812b31646318c65012a) (ReplayFast.packedGroup 6 0xa0419d85eb128217843e482bd07aa28942e585b681df02b44f5800f14a219c42fc89f70546088450a804f22ae29341218a06815b02b4523800f14a221344728a4b0fae17342909247149e190c8358a2504960d240d040ad8062491c5274031801e29443eb84af25be21344728a4b050216ec395886d0fda02d47f3865309ee064c1a88793142a15ec4fb87991499003e426800f248e293c6688a991466291c11583850f563c344898a25149a02d433285dd28a200c419d90cc801f27ac056800f247650b40278333149a281c33280ef0a16188c5128a4707b211bc281879f0f3a03cc525855d142903be91d8333285a02b407c89f7046218542f780ef016a281c4f589411496072c3668a2509ea412c71240f9a4760ccc503804f149a27ac11082a304862852077cec3051e29da007c0ef14962504527800f016a02b407c8889144903e699580f881df27ac4a08a4f001e02d48bc87ed01de17bc11880ad0b8e162476180370b6e0ddc0e3828f122a16b4512878701f33344519400f93d6293c2e180f9149603cc00740f9815a27ac527872b0fda40c407c8117148d03e633a847509ee1dd4489877f01f204d4a178a06822f293c321921481df27ac52785c313ee03bc34f40f392823b0c01b921706ee071c48a8a2481df1f947598f95142902b64f580ad016a03bc52780f322f103be05686af285a143c06fc52507c2209c39440ad93d61abc0778a4b015a48ec06f83330af6281c3da8a14815b03bc52580ad01e71f947599463142903be357858901bf064c29140ad8e56293a018c5c1006102ae0088940805f377401781b0814b15a422091e8805f00bc6ee404985b618ca017c16f0c82365c72e8185031e06446de8d431c9e03b40178e2b052609bc17c80490dde1c1438d888b18f206e47228d751c260b8c04bc00d084d01260b786411b2e39740c781851b7a06447278097005e38ac0248e5702aa350c137829300ea1544935884b0156031462d8d0711ce395472983cf072a4ae4214889a80930be46a1826f095e04f425881211ca61c24383871f0de249ac0248c5b03ce39542af9308805f39740c8818f014a00bc0e08f02805f02941338045012e12bc3208d971cba06146de80ed0322393c0c78d430aa205bc01780df1cae055460c92b91c3e12043298d0710961bbc37d8705111639143408f49062602b416688ab10be18cc0798d7481bf025c3208d970962394c2a88e5d0322063c05284cd1e924724306402f814a099c04b86411b2e39740c28dbd031e350c0c8803b0aa205bc1d680df1cae12c472983c3078e0f0472a8e5f1ca2316c017926b0dde4acc9838e450406083c709822f0531037e72e8191031e15440c28dbd1a86393c1e783cb078a39547288e5306ce4adc1cc40a58aa207ac72e81850322520a04bce5d030a36f40c78d4300ea19046cb80ed0322393c0b780df1cae017438386f1012e395462d9279250249ac0528e531c56099c210825f1cba06146de816f0c82365c07680df1cae017438386f1031e350c04b8e5518b606447278075250238ac93582671cbe45f48e98e12812f39740b781851b7a037c04b8e5681bf19046cb8e5d030a0644727818f1a8615440b781550862037c07180ee81bf05bc72e8185031e10c40aa8dbd032219046cb85511caa037c02388e7097e4ae477c8f331a0e045c72883f1054e10741f7905f26e9045e25f840913661bbc1cd8d7481bf39740c78e5518b619046cb81851b7a03b40c88e4f1a8605bc72985a10d760ec406f88990e0e35d444581171c8910c61e783cb078a168206fc6f10ece4a6493c813f1a0e395406f8e5081df129c0368e2b052609bc39640978c82365c076805d0e061be4071815909c606dc801925d0a5e391404b8d7523ae03bc93b8e5b1c921204a0b82cd1c2610148d682ef0bda10c430646bb8f02063c72e45519a6a377206fc5510bda037a116c4390179025e11680968cf70b3400646418362062c72e417f81ee05fc878406b80d607d41d18365188510269368f3b1a86316c21091a881bf037c2048800845b396c10bd24f0de6085c2e6822c859f03a424c82cf282518562e487c68c0719a489545fb83c60a8c110931c8beb170c43645b19e8e4fa2125c5cb07c217b43f38773049643222c1c5ff049515ae02c943e8aaf3c3c0dd8f492589048607682f9024113162fd85f50ad509ce042816484b317840f18272839313140e482588a971aec4f644df8c061f6209ad09526d103ee07d8134861711d432c881484c7250428487d6816b075491d80b506662c7a05acb5504c60b341858bcd03aa02d45738a970546088415c8305048610545e48583178d105697f8dd10a95098e92381d586162f341408415152e0c2c5e681d5053e17ac8d5830b179a23ec05a8415152e075414f8ae704c62c7c5aa857b0f9616145e442638bd608ac2e685b70caa0cc49a790d104c622e426f92ad0a7e143470041d586162f343388b550676105454b81d50fca1fc47d887590bd617342ab9367163d155e11585b707aa4d3c3bf81592081075620a8a97179607542dc872b178d142628d8010882b26ec47d830b179a23945e38bcb082a1fb4395441586162f341408353147a2d5419d80b515ce0a8c11087270e624d548868877170a2e8c5e4834988b6174a185c30b147a256c16186550616))) (q (q (ReplayFast.packedGroup 6 0x9bc0d7805300a20104021805500ae097c3e7885884bf0e6c19d8375022609bc0d78041008619942ee8fcf0d661fdc365910f1fea0e7c12f831306ae158415e8c890b1201321cfc84f108a16e4420439b86ea044c13781af00a60144020804300aa015c3db88591fae1fdc365910f0e56211442785b91fea21021bac26f008e010402183750f6e1cd4429437584de06bc08980470e6a24ac429876b0fee1b2c1ab82bd1fea21ea137c1ff00860104006816f02261a5c0288045002a0154137809911ea144c3b282e1269e4dac15a837484df09bc24081ff0d5a0034089869700a6014402a80570a221d949a794ce84df3f340218041034606bc089851f0e6623b46688904835f014c028804100860e6c0b781af0f9e09bc1cdc28106a6046419d811300a6011402188491bd2375c6ca88a905ea1df43aa8037109d0a4e008800e82270104021811302320e6c1cf829310ad0e7e0898917073e01041cd81190086068c23f834f125e235c33481590676011c021889f231a1ff49e886cf0a56243c27184d8873f1f5c1cdc39b073e0d4c1cf833b03fe0e6c0068113008e1cd4493892f1f1e1ffc3ac83ad113e2e04775887e875b0e7c1a7839a873f044c08c88d7050224bc1a08dee87371fcc020811310ae010c08c87ce86270114020804306250e662f585b6822707fc0898367a2ae0032089d1570fe60e64029801703fe044c02881ad002a0ac41b3439980a6005c0ff811300a206b400a923b248e0c641b3cf131b4d0d56469945711950d26754948d1d410ca600c852286433bd435843139b0a348c0b88da88617177444d42bd844e0aac2f790428553199c86e41b98b7a06e2147c51f274d09660288055031a096415a42778442246a131c26304ee1fdc7eb8fab11e509de36584ad1fea21aa131c8f9120a17d44434259808a01042f7829c83ff014c02881b704b207fc91d883484b3096413141e58bde079212cc27703fe20d40298051008e015402b834f066a0ccc213881910122044151822104860962131c2770632098c401427780a601440db8277100611fc9508159051e0a0441e428f851e207c2f18d1b0f421ff4358866910310a3e022812b0a32109c9e8882484ef0104021816f0dc209bc3db41ff851e0104021811903fe0a4c40141ff823207fc41e828f0082010c13b81a308fe20c40ac833b0cca4442149c7f30fa10a3e0ff883d04ee20c4332828f0e66430c410428f851e07fc28f428f83fe20f413b88311fae1fdc7e69499103909de023873484df05bc3f9425f808e01040218ca883ff19dc418805300a206dc12f882504de1f5c28e8277103e4a841aa81ff201d09de137819b050109be0298051036e200c3f982638082010c3e7425f80a601440db8017002a01040218777100605943e742598e6a20c2117c66d181d084e338916a841f253c9ea800c84071da438341e78caa22dc31941e58b9a24246a887b10556367c15483d10fb9077e2b8843e837311b41ec8782826b27cc5058a550396252424086cd020a28b40d880df265628ec1948d6d1b9a138c6a2921f0d25048688f882b09b5016e3b9805a822f43e488f80f28033196400c86790616045c355831509061a9a08bc475003219e43bf85170cb2064c6f8854b07ea1bd46a740198a4a0064489863705960b2491d831b0d4a11d427b8733032637c445783f50b6e110426e40f9929a3b144bd40199226111c32c863700323ac447f8337223e1304079c4750945006600c801f0596111c23a865901e62ab425f81de80330b24165852500322174399802680330b2416586370a4a11d484c8019004e0f9c1cf8337223e126c26e40f38cb2240a00cc65900aa0144029845d003103be4c980ef01f22684008821312b217141ec80f313a619c420d8cb1009e273a07cc0f313a603bc4e180ab0baa417c4b389830c9e19c49238e0d0836256411082a31326090c8b782b9139e1d0438a855b139903ce07780ab01e626842ea905f12ce03e405a40f381de0044357852301de00444e180ab1326047c079898306660edc6d240f381de270c23780ab22de1c343a140ef822e37c432c84750cea064c0a7926f0af613dc82f80ef001e03cc4e98347009e3f644e78297202604b426b411781de003c43a80b501e6274c19980f99306264c326846d0cd20ae42cb40f381de003c75b8679135e03cc05a864f08da0f6c281879f0e6245a420d915b12b103ce18586590cf21a1c18a8d8281df05bc13180ef016a417c23a865913a619d427b89131be2064c15b8303029e49bc0798519135e0f342f184dd11ba264a079cdf10326087448984f70cea417c23a84db07420ffc13b829681df274c077896f285a013c4e786650902143c7788fb3135d03be33a864f2476013c02c89cf0d1615ec6118992815b1e7c3fd8ede806317243f0402d8666437a007c00f14a21f5c50a81b1128203bc91d8a4f0062291c337800f14a20a0419d8671015a27ac2f585f913ee088415180f30b96440400984a10b6e29340168321048609640f28a070af647aa079c94101de48ec527800f14a221344728a4b015a27ac512937d25921caa077c00f14a225041408671015a27ac18b85f9142a27dc0778a4f067200c432a877f148e11a433780f3149a004c2598a250b221e2a079c0ad13d60a8c110800f14a221344728a4b0b7e) (ReplayFast.packedGroup 6 0x34522815b2476491c54d947d171a06c406f8db706323a5419f8b5c811321d49238e0d0ce2193c2f5804f285a086c3eb82810a1e0d4c18c8317062a016c39485870dbe022431982651e16412c0e28100870300344e0437387c220a20efc1df0a4909e62c4853a84e30e04034830a80b71724468805b0c2108963298c9f0d16055c84881bf267a184a111c33b050106be127840c834f088c112847108e6002a086c1a70a05016e06c887c80070edc5c48b370cda016c56a833d03c6000c2f585e1021a2dec0d782a70d8a288405082790b92259c58582b9060a1f2c81b85fb0af61d1c54191ab0e620a7c138427997122b5459b81e30a1a38fc1b98d58835f19b419e81e30a520e543e087c31fda1b443a4887704f240dc5418a2116160d4c86c410d966e000ca1a8eb714422e0c08f8eb70711000e1db8b8900b62b542f08b8d0cca0d1435987f90e8a06bc1db805b15aa2e340018b8b068a0eb40868a82875b0edc02d8ad5171a2e242f08665068a1acc3fd873107a62cda086c5b9021906be5858699166d000e02d8ad5171a48ec00183331615000e166899d001a288492380031505016e1db8b8900b62e0c0d78e0d171a17744ce800d14420d1c0ad8872835f06bc7068b8c835f016c5c183c515322e2a02dc3ad078a2e2c33a877f08d211f423d805b0bf22e3202dc5ef076e2e2433290cb1fae190c7bb87ad170e2dec0ac85c700b606ba1e2c5c920e50eb61d68b8d0cf217e21d6cb0b075a288459b88e117160ef6287942c876f0edc5c6828106761f5c0278b8b0e6a4aac7618b870c8616142f48e0d15aa51dc54185cd11de46ac922949505664f721dbc04f17161cd459b834125563b0c5c385bb0c86180a1d6c00d13390e7e2ca83751b950e6e2f58248872f17ac47743898a1e38148c98da2870f16bc2d480d9085d079e1c4894703ce25241c387e51d66518c49b42b186ae0ac21c4c1e712920e2421385e522ae24d4923893105460a2c49b4389871224c41cb83351dfd0e5e1c48931066a455c2f7861505561ae48ed8c5d0b610e268ab893503ce25241c489430c96072c49b91b30e6e3acca314389a85a013c2f7861514ee00dc2c48ec3128a3c3c94b80e507921f741b7841e870f0e1c8b28938870f3fd4395893112860e1c76a914712790e1e8878934856f19d413ac3970325092686c934f0caa1734122c0851071084e02a872083cf084c2fb81b1048a0f840f387e7049237a20f3c9310fae084c0f389470a2e24fc7fa87e51f6224940ac8fe10b32167c3f687310e4e170c12283ed084245ec49b8427067a0a8c13a42458fae084c0f389470a2e24fc60489388427084c29087d684270adc122857b0426079c4a384750cf2194c6f884f7029e49bc1c3837707110ade122821303ce24e433882b7127e144c1cbc4750ca637c40a783368713151c4a142b783ce251c83586430436250a122c213048a064c49f424590b61f5a109c93d042624fc75b893b10a21e843f781e7128e086c35189428427003c49e84e503ce251c3eb821b12861cac85d87eb0fde24e43c486cf0b96077c772893b08a6166c922894483cf19c410d85c9285a079c82f89390bd61afc36083bd0632006449f905b0f461d643ce846f0a42196419d8943009e251433582130c661234970830327da0c5c2054213856e0b0c46f8934812b084c64f8c05012a09120f3c50f127a086c4a186490bd61afc23681df127621443ce804f128a455c49a9115126d077e3d5845b0496077c1f74015802a079a018c01500610b5e00a82d6812b005404a4385802a18b21c0c01509550dd600a839686ab00546294313802a1162185c01517750be600a8bbc858b00545da42bd802a22ca139c015097109be00a8c9684c70054643425f802a155212cc0150709048e00a8122843f0054474421b802a23920ffc0150fc106be00a83888353005445b4087802a021a0b2c0151199046600a88c8822700544634101802a231204cc015118101b600a88b880af005445a4055802a22b2013c015004d014600a806c808b014400a805508c611940228331058617ac69a88d5036214bc801877706a62fd417686c31fe618d47ef93090202520c1c081d880ab011419885eb0b961844305821b00a2038470682b480a709943eb4051a2ae0b0c70280510cf21d3c2884051808a381c2e585eb05020d4c18b91010b6d011600a82c30caa172c2f580450eee19e440a88c708fa09ca022c2c3271e19542e5828106a61f5c0099101058a0112023c24b0341011633887d70852148422f8d5f1185010e00a864720d611bc34e87eb11ca289c3108a0c8083249428383d9054d005e274852a802b0464089869703fe011c0228017002a0104029805102ca00340218fcd0256144c02b819b1702146412c88650e6a2a9410f830b1f35010e02981ff002a005c0b2800d00a206bc0898697008e011402180551702147c39a87330a220d541318dd505f2363a02ac053002a005c0b280410086097a028c0530fe607fc00681af00aa23ac00a80510132044c0298697008a010c28981a903362e04443808d11b6343467682f91a0906a6089869700aa144c02bc041008606a46f240558082010c02a805704bf06a46f3405783fe06bc7e688f900a6056468d87a10fde015400681131702147c443873322f2241202ac7f300a7)) (q (ReplayFast.packedGroup 6 0xa0e7318201050a3872108c3bb03be42dc73d41359dfe1452066ce7706fa00ec7438e77096204f41da84c7019a39241da8029042204fc2af85610afa1084718916d0506031c6a440cd876a00a40668134850b398c0fd8205041238c47248e87050a008c158414b807e052c9368e78856348948ec8285058e043c79c425384a6153ca4241df87660ee473c83691ced07562b680fc83871b9c8e541c1895e0a4a077c369086e47cc8e4856f03820dbc2db40c38ca604b46f840ab8cea11d419b877f0ec1028605580ef03be02844e98347097a07540e189c3265a302406187f68387077c05580a113a603bc1a384bd03aa11d433a877f03850286050828f9c1a109a0e1c98311c2264a050c0a113a61794055834301de077c25e932303aa1fdc7b180c38d960ac2050c0ab0686077c2f586710436264c4e6828f0a6616ec32180a1008a09244d08959044244b44d78eb720d6270a050c99313060c1410d89cd057210544ac85cd015605bc3eb85eb04ce08ac06181df0b760a3c338828101de238c4e18517135e028443681d50ca6244c23a88b1038634da158c9a10e562d6a055c0ab001e0ac428c89af01de077c16982c31702244c4ac85f503a90b4e00782b10a12274c05589930cd214644d785e313063f2c0078993056214244e9834103be003c05582b10a3226bc1ed8f731d7a1ce415c86470a12274c33485e3095e1acc3fc8745060a457462282d2856302ac4c987d713a60d040ef86690cea0ac423a87750efe04744c1864722ba0b5660f869c8563264c3eb89d30682077c07784bd03a9064e32986751be2064c7ec814f10850a3e0f081e30852273a130c0f90561091632a90d9048a4d3a120c513094908fe2e88372844b26d48a989d883d30b0c3d941df81de27420dcc00313ad06ae1a08990834f0d5c51441a58a46381a09ac20722d904c622d85ed0b9625b43f3408b8556089c9e440219416072c4f94003804204c44ee85bb011611b42a0882d000604d411587ab247226da09ac1310a22008409889dd0b76022c0018541101621b44db41318042262c2a0808b105a000c09881b103be381a098c04f0c9e48ec0828131136d041637682608043069400185410042144440581a68043069400680030a82008406fc0df26550086006808b0a8204d40d885330a4a013c0ad91390f461c4c3cf800d14d636dc0b5810500422c6c5368b3103ba0f6c2ef823f1b99069e00682d4834b00340d8800304561eac29281a5066a379a0d2c00d166904c6236899b13b648dc428408da3662872045c08b1642000c046815117a6270454d85bb2246056c2a487e50af63ec468d940f174d02360a88bd30b762c84001822b138200348918a450fca056c7d88d1b0f562e9a045c3811489000e0d28003011a06ac0988b5d057205445e985bd07b2192c18290db0fda1fac3f887710e761d641688d5d038e0fdc045822b27920a7c155865d06b506960d3837907b20234098822b03d21e7c3ce87a10ec61fbc0d290db037227720f4c7f5034d06e619a85d720b106ce1ee83df0d8d06962368c26811b04c4325808d138226a44b081cb0b9e1ee439f9342811b003409881a503662a6c0a88a45011a2f4c0ad90ce8367003436681b313e506960d28b8c835704c432581ab000616f40dc8bd30d361f947d889c1001a3c6452241b982a206ae33081a7826226a400681a5820a29ac516413196422c4c596813109c6139459486750cc215ec876916b166504c65898b2d0b262c6c2368541105a06e430e84530af643b459985c90bda182a07cc151247600c4a1640bf8a324c92018c1e90cc60ccc0068031084e0bc419a816f0a1602fc2f6804f0bca1ac43fc87450a7a0d140d380f907962fdc94b40bf8a1607a4178833300620cd400686af0cc618dc21385e5009e244c28f80bf06761acc3fc87450a7a03e41e583890d32257205fc637122618d42e48659065e16bc11b822525e219f42c4828f0482008c05f8131028e381a05fc1ab034a035405f428f8ec2075c0d2422580ca01a427e907724ba0f2430393a683d30ccc01882f10d5e172432c83cf07ce18cc164831506360af4a16850b044a163428582250b1e19642a5863303d249bc254851f09fe21542f841e98a16196424a928b07c607a434581bf1246353c65a8451051d0f9e1788333001a00c421385e508ea0c4c65e833b0d661fe43fb87451ee650b4234850b009e415429e43d388f20b2c31943cf86664902018c333046218541a785630626520c1288031265218dc12fc5ef0cb2013ca16825f044a152c2c68ab325163ef448e84ff04e50bc6199800d066a0bc421382310bde0d3c12893290ac6520c01886371b0625844c5899b04be089485389d685e30ccc006833505e20d4c4b0898b13360a8c1108243079b013c4ed42f18666003419a804f0502276c4cd896105e2262a0d3d3bb068a1fec0d38fe728aa20ba1e5cec5129d069e07c81a7131a0e244a841a7a31a1fec39387f7034e4bfc1c48994834f3dcc2f28805129e0f2c82a81a711050f2e02683d91d7d0f161518960876f19cc3bf43898cd21c8a0a8d157285a491c02783890b92022428783b7001a25544de86651fae1fdc7b983c5084e1ca41a28eb913560544181869513710f1630a856307aa44221dbd42d0a1e491c0d883ad81be381a1c4c0891382) (ReplayFast.packedGroup 6 0x367400d8d79027203a46f4804b8212042c16680b2807f3a146f480ef00ee02040398e790786039c73f80331b3a006c6bc80e9027200ec07184670b960fb401f84af09ce3cec1d193091e6639dc1b285e900d6310c1bd85b700a21d340a986ff1cc6042c1028209059a36ac7248e87048e04da01fc0810066367400d8d79007e4b04622403f80e639e407180810786039c73f80331b3a006c6bc81390076012c01f8087030a3c447318205041202a4724407380ee039c73f80331b3a006c6bc813900760ecc2588e850102021c6f480e300e639dc04780cd07da135422740cd81c6119c47b8fae811f039c73f80331b3a12c41d9801b184235e2040c45301ce39fc00d8d7909024e842428e83080a04d452f4077811e00cc0738e7f1b3a01dc73c84b10842006c6bc80811bd2038c09c803b010e01cc73b84c7027d021e015916c8103039c73f83b31cf201de21a8e8480df01bc7424073879204ca037c0ef01ce39fc03784e7009501be0408e79010e39ec6f4818f1fbe0354019801b1b8201bc21080771a16033409280ef01ce39fc00d8d790066367409980e9027200ac01d816700e64994075836504b501be06a80e71cfe00cc6ce801b1af24f0c8dd801f00de342c6458285019a03ac099c1f50506054c02840eb81d204e4015803b260e4afa066c0d51f59021e0738e7f0066367400d84391bd2063c8dd822d1a160f241e893a1019902066f48087088603543ca818f17fa4f0c9398d0b2322370404080eb078608b2075c0331b3a006c6bc80e9027200ec73d8e83024a13142db840f25560a5c240854d0aa603ac932412581ce00cc6ce801b1af204e473b93a107e2070a077c0e71cfe00cc6ce80a101de3a142588e79024a021e6f4801b1af21e545fe8086824b00cc7428de91a92367408d81c101dd046e0bb80f7a4fe39d2077c0e71cfe00cc6ce801b1af203a409c804b01de03dc0fa808f09de1e4437c810b059a4b0c6f440f78096039c73f80331b3a006c6bc81390056208a077c04b01ce39fc0198d9d003635e409c802b007613cc73180e71cfe00cc6ce801b1af204e41418e77274213bc3c787910e021be4230830723fd012e0738e7f0066367400d8d7901d204e402583bb07720efc1d981df1cf639dc7438e791bd20dd473180ef024a1c243a580f71b560c3207bd1f1080a3a0a077c0331b3a0bd40778e3081cf3a140738fdf1bd1039e6f48dc101ce023c05b8e7b003635e40aa80f70236477c645411b9b8200cc6ce801b1af203a409c81090dee1c2c0f3818f0322352473a807502bd03de0198d9d003635e40748139007605bc0b881731a9239d49318c3112ee21846858c8b088600bc73180cf1cf20814a6240e784ce37a4073808f0066367400d8d7901d204e407b8d49036205bc0c28dc124d61bbc37d81090cf6042a07bc18f2539039e6f480b71cf603140659391031e3522002c3b10009023e240808e816f1dbc6f4403f9b82006c6bc803f1d0502a63048e86803737a407b801b1bd200cc6ce80a91b82039c06280e101aa036c0178d491a1605c4014811b1cfe04f41dd81330842108c73c8f3b1cee02dc38187070dc61bc40fe8093054249aa05bc01b0152370407380c51bd2038401780d51a92036c6858029023639fc1dd8133084201942118e79074600940198d9d02e2018c076805d016e49ac93e826703d638c205bcde901ce036c685801b0152370406280e1005e03546a48029023639fc1dd81330842108c73c8f3b1cee0fc403283a306ca00cc6ce81710dde1d7c05b84e5052504ce0198d9d02e203b48d486ef0e0a4c1c938820703f239e4097ce871e7a38c208dcde901ce019400d894b183103ae4788e8681cf49546f440a99bd202a46f480f1282a3a1493f865a803737a40d88de9003602a60c28e8480373a146e080a91cf23a0c26784c900663674076801b1cee03ac73f83b9095e37a40a6811b01ce195416e805d0d1a387438382d91cc605b424c40a98066370407583930eb604bc24080a8825f006c73b80331b3a03b40758e7f077204f425780e7203d03ae4a580ea81ef14bc73d40eb89f2201c6f4814d1219006e741849f1bd247dc011801b01ea48c433a801481cf37a40198d9d02de05c495d80d51a9102a674180918b461442047c92d1d0500ce0198e84810f322c6e0403f842e322a019cde9031604cc6f4818b006600fc68580cf052a39ea019c0331a1600fe1588de8806702a47318e7f028603dc1638dc11bd2051c0c580331cf21344108929b025e008c0738d79216e39ec01f81c307e239dc0a5828324c900fe0148e631cfe050c24093a1029649b414192ab1a921b541f692f6806703dc6e08073005202a47318e7f02860b1c6f4818b007e0ecc04381d30db61b5c37286fd0f4a023c048823907da05d4240911f1af24e8401980eb1c3a0b348d6838f22063a1c2a08e310ac215fa0bac0a91cc639fc0a183b3005200fc04386db0dfa03dc6e08de90316472c88f8d78810f03dc6e08073058e02a47318de9028e062c1028209223e0a0c7248e87050a021c73d40f782fe37a2054cde9031604b431880a902ea0b1c07b91c5064d0b1e6f4818b223e35e46e08c8b0563036c1f440a9831602a20bac2b11a9237a40c581e7015239d40ba817f1b8102a605480631e210ac66f480d507d10a1673b93a10dd1)))) (q (q (q (ReplayFast.packedGroup 6 0x2572074c24b26ad039e48982db066d037e32c9118819b011419c40b981ce02e44cd80e70172037c16180cd12c2244c4e5866f08de20dc41d80a11fea1f943f787f11f621b3c3ac89251fc2005c90b83df07ba275c32188630a6e0b040d9800b0a564e34488852d06121b22073c04501bf142c19c802a81ab072c9a140cd819a016c285895f0172277419c8cdb03624c0408381dd13aa072c6e340cd8a1602e402289dc808f011c29040c78436013205cc0c70172035490b8c77019a013206ad2170172031c2e180cd1ef626c406a8a9913890356329867510ba244c1e982c9004e08dc3d540cd8cd2190c3018ec70f2e0d2c0ac856303cd031e05c80c7084e253c2f3898f242e2654321872b242a1f944c88eb312263f5c16485f3132d031e05c8231129e170c7bd87ab131d02e605c850b12be028406380070ff21fec21380cd139211bca2489b5242e27544cc80d50c42016a06ac73110ee2764339877f02ca4e02066c50b12be031c05080070ff63f9c81883ed090212bc23a8675122626643bf82c900b6041c4ea85bf1d92454430f857b0eba08bc11240c78a1602e43cb89988173172c28583730bde048c4da89130c1d016e066805b1312417c02d80d51311016e06680c7084e02e44be805b1316209c02b8ba51302244c06f40cd817225ec0638427046225f402d898b019a260406f8675122611d41648f7d1312185491d831504bd033605c897d07b6016ca1c898a818f02e44be805b1316031c4c480cd1efa25ea066c0b912fa016c4c580c713120f6c2f18f751ef626042dd8985242e037a063c05b13160d1413380b912fa02b47d587310fee3dcc4288d1b02b203e413081e722b6253205cc05b1316028405c89810cce11bc86287a7018e45dc4bf40c781722604237805b13160334063842701d22624285897b20aa3dcc3fb80e681d3016c4c580b9130211bc0668667218a1f9434b872b0a2608fc4c240c780b6262c05c898108de033433390c50fca17947ba8f6707b21fec4bd8fe70a162624395898520c241bc4c3857b0f3225e205cc0b90a32079c02d898b019a03a44c4851307c2209c21380c7229503a606f80b90a32033402d898b0a1600644bd8159110625e205cc05b1316033405c81e701d2144428783e10baa20a40d881a681d302e402d898b1e1a261c7eb87fb1fce1dd41d084f70ca60e4c3e9857b287e05243f440b981721dd406f40b981723c344c340b980b6262c4bc80b9072603a205cc05b131602847eb87f71ee61fe43a2897902521d8408e816f019a203c40980eb1dee02e47af812b07c21124072850f073a30da075c669084e1e5c0f183010c4e0b0415f810d024d03a67eb87fb1fce159c11781e10256109a055c0ab0ee9033602d898b019a039ea318978819b031ca168988818f1fdc36584ad0e563d8c4bf8985242e25ea02dc05b018e1de421340c7818e260402d943512fa25e40668aaf130d033602d83531fe5011e2e5804680b7079c063898112f2047c3eb86710362016c4c480cd01f6365202dc1b10ce20a040f380c70bd6016c327923b01f60c643e740c7818e26247dc877725d6037c32c84750a7e0062063c6971f721ddc06681e7036238142888475018d037e06a897f01be262c4c48cab2185037e06a85eb0d8a144406540d581120354027898712fe262c33280d71de225f206bc675247601647ec804f285a193c2878aa9020a037a06ac04f130e48ec327897f01422604272866b0112262c87285dd03ce1ac419087f908a61d8c3c4859b12fa17b40828a7712f641fc4c240cd8ca625fc34b8511019614744be887904362612065c1b11c09031e06385eb0d2e205470285130b96015c2db40c7845608c44a6915f084d030e0c081b0815303042f6842e814b38d4726826b1a99025632a827080830fb4020408f923e379203bc44500ed00fe317803e810f19c404a40818416155a03ec23b082101de06b887080eb093445f407389fa13fc028400380062952038d0d300f901be28b80c30d6d00560d480150e9e0734080401b80363d3439e806ba69e003200dc01b00d636d200dc01b1c0900ee21d828d070e10ca00dc01b007603540a68c1a80d700ec0a68c4080373a4c01d8e05003601ac16682e705c2388c73680711b460bcc736820101da05cc07f406b829a035435e404b8cea197a01fc63508ea1db201dc7650076063c544403b83621d92019c1bf035900ae6f4802b018a00cc6a480cb018e032473d8d0b1c92180440083fd09c100ce019873d031e3a12019c02b1a16033c73d8e85031e10e47d780bc805700ac73180ef01ce39fc01d84e51d0a37a40378d490066367400d8d7901d24014017803f02de06140c8805d1b8239d4383807504da051201fc1b11bd100ae00d80e700764e840778e7f09ca00fc73d8e85077637a40198d9d1af203a40158303050604ec07b403b9bd200cc6ce801b1af203a409c804b01ce39fc0198d9d00d612c473c84af007e39ec74283bb003635e409c802b00761bf436d80731cc60b3c0fd8205041238747188e491d0e06ec2b781ed014a094c797827b0b6d01ce0198d9d0076006c6bc802b0272039c73f803f1cf60eec37e86db00d612c473c84af1bd24014017820703f204ba035c0e71cfe3a146f4806f1a9200cc6ce801b1af203a403586f70e02046c02e406b8066) (ReplayFast.packedGroup 6 0xca2020c0470d5e00d40059247009e50b44e380b91fae0a9c3fb8f730082056407c83291f5100b60238035001601cc1998eb1054e2644441815901f200b2039c2c31226011a016c6af0059011e0a88035806a17544b3864f0d52011c240800b009e02240828073139626b4a5289c680e700d42ea89670c9e1aa40278047020a016c0508073198e263ca528996808f00d40d89247008e1abc1d64047806a002c0398047139501ce01a85d512ce016c2408675022604ca01ac481077900be76e86b480171724076807300160cec2579247005e04ac21385ef0c22183409b83d10176381c344821d0a3e1efc21a8034826f00bc1ac833b095e497469a88d50ede0dd47348c95180e3662095c345078900d601a858a81db088c00540e58b8a09da039c00b095e491c03985ef0bd217b42f59305084e147c1d48345024e3a82039c00b06760a042e480ed0c160394005833b02520ab43e393d7285a013c1fd836f0a1e01cc349909107d605243ee834881db15ec005833b248e0a042c493d700b604ac076842682570d14095896081db002c19d93d700b611bc140804f0b921f1c1ea85030f3e1e741bf9031026e266c0769466826f0d0420140eda48e4f5c02d820f22a2029a018c6090d25002ea16800b00623a540058fdf1bdd00c691d800b095e520c076832f04623a5414084af0a3e148c01885390a1d03b62e48637057a360c31440d981b22542005c0a1026e176c3d0846f0a060f7c1ee859d055204ec33386b50ff21e343c2815902de11bc050918901f2016c2728f9d0c9a431c25b80ed09160aec005413b826e1abc2578138807700ec14841398362069209bc137027204ec0ac924712c2109c1518221009e276c8c4805b0486266a09dc13702720564257834f0362148c0f3899b005a48cc02d90a5060a378209cc15906a646240434137826e0d4c2e48967010d04de23785050f461c6409b84270f3e1cc49238961133621dc1e64137869e0d440f388a7133504860e485448033048400c87cc826749040dc4025a69e058c16b4015804a007400a4127936e276c1ca89ca823b079c1a18426823346e42434027a906009c1974113859a0a041a98086816f193c33a8475111a0062043c5eb0b92193c33882810436491c706942d0fae022491d804f016e152c043806f07a60c5418b93d3026a09bc1cc40a58bde09f203ac0750149040616f90ff038903fe2068cba81d70eec98340498caa012206fc5130172144206cc0df12a902de90f904b0c19029e0538b6101222dc44ca80b7132a02441b38b70816f02dc50b409181b22dcc0538b6119a22d2c3698f0d0121036606c80a70eee2d8206cca1701b22dcc2d9899481b3029c5b087d70a2e38345a58acb0a022652053c0d916e6029c54c8b7081b3265401582810fae49fc18c8dbb02b60d4c50b40a7a2ae2654a168b05001a285c0538b3d024e491c02640b796d205bc0d880b716e60d1c0ad85db186a1e8438b81511e3205e40bd8b3d023a027c758850b108e0c6463d40b79d6e2d2c2808e0d1595029e2858cc116ad02467eb8b6e80bf014402f809122ae18442e584068123014402f82c30b2a0cb406c8f4080bf014404880a700be16947a080b701b322740cd8e06816f014402f860b0b96455c203405f8122029c02f810f0c0a17fc2c480b71e8218e470340b78586059414388cf05d1029e02882c3065a04642d785a5119e29dc14382e88123017c161805101220cb42d785a514ee0a1c17282e88123017c04882c30266195436e91cd26a20184483818d016d024616186550cea244c319811304761c7202fc2c300be4e3c2f58f390266014404882b505f2173483b409180be17ac16180910266029c7a0805114ee3c6c1a982b326020762053c325050102461618f1b00a20244196405f85863c6c028805f014e0cb202fc2c31e36014402f8f41014f16bc048ca77050d017e161832501b2017c70386570cea0d5c157809480bf036425782c31e72017c05380510caa055c075863f075618d423a818704e6098c1ab816f01220a22075c6810c65036619282c3016f381c32b85228153412406c87c7015101d66748d3b04d23502033c1ff004f08dc013405180a20c4441f814d022248ec033845b01fd019e0288311107e0b0c174806710661734028831105860ba42fe860900ea12ea033c14d00ce20cc2fe86090b1207640de82ef09ea3792028c051061e02dc32a858f287e0b0c09980eb19ca20fc09a852f1bcd03ae028830f107e48ec0754051858a48ec161805101ca06347a0832d05d6101a028c2c524760b0c0288f1b01d7144c2978de480a304dc162923b016e0b0c32a82e30272014410f83c91b960c2c0758100826f0b1491d81370273038c2034137816e087c34941358a3e0994140413384321e6a097c73d0f9d04ae39789d68253109c2d5833d1335049e78c870f2181049627b8675066e447c23b411b88ea2052086c665219500ce0a98032808f1f5c02780468217137c33d8c4482130db41c84033801a00ca083cda11c7a0bd47354101833203fe28a8de481f7194c31984910d2103de350869e81d73d040cf832c81bf03ac4b080b901d2086c4a980b901be257c026864318ee39c415b895681d703ac077d217009903ae05c8541285a257c63b8643242a3dec395895712a61f947868eb31fae)) (q (ReplayFast.packedGroup 6 0x6c4036c13b1c0900f60368087036204ec6f28089007a4dc41a38a9b228e3d3c89d406d810e16cc026808702b6066424487130e321d643d4816902d614ac29681410776033c4408885090203dc257916d00da0c249c640f782b62a8c453806c809b02b40438aab009a03dc534404d83d2013207bc8e100d901360568aab010e2a7499687f70d961cac026921722ca2a1a056c0ad010e03dc54e8c09150e0114534864700da238c10a804d0a6a418455340a58fae0a042e59101014903de24487a901ed06663d187f11ea503de043852b00da138c19f86530436241c63b830301ed02b60568086818f17ac6c1861106763f4a060c199221d02b633c865307a611d43bf89131d6e37c4706802b212a06fc18e8315018206d43db4087834e278c0cf89e7015a069c4f180c7033627cc3f28fb10352021c4f241a9818e50344f441a7818e30244f4419f818e27a4849800e818f066c4f980c7043631da063c19b13e6031c0cd89f3033e3adc4f2419f833627cc0cf8679217211a403681a50efe277a0d2c3050ea9067e0cd822313e5066e54c89e919a2279403686691e1a27bc2ee8fc483333e8c2bb4195811200aa0c9c9ff21da280a012cddf093a363a00ac0250cea00520c7c05106ad049e1a0812280d304ec0b780ca807b05bc0d88655003601cc6968cdf1bd6380401e81f70a46441c483406180d2018427d838481ff19a40a440d98016034e0d88de4813f191c8388ed1228e036202ac5ef0b9a089c484848701150056198801480a317bc115809f0f62266c02883f907f6015204fc18f133601443de809f01a5014609589a90b82014443380ff06621cec02d87eb2245014615585ef0f621734093805b0caa0cc49a7805123b61f8c0ea8558824f173409589a90b820aac2f7822b0c8e049c34d87eb0e7646cc0e393c9090e063e2c28558824f04ac32381e113b6073c336833b05aa40da04fc2ab13b619b429a822b02561eec3e18f730d961ce43a4818f013e158c449816f069e05641988fbd09e2016c0f0864705720c140c187d505fe11bc085409f93b6063c3de89b70bbe1ec402b87c30e921f047f687bb1ee60f5415585ef0cda079c42889c1067e064c9f4809f085a244c093419383c23c3c81b8f1500b5063e3e187490f761ce415589db0cda04ac0e7833b01fe0784787903726260cc402d40ff90ce21a419881c711fa016a069c2ab0bde276c33689b70bbe04ac07f819527e64fa406986b90662016c15c818f060a26a42e08192832b0aac2f785cd045607847878565279215ec24385588327191c43481c719860b420c7c2b90256191c0f387b10cda26dc29a8057032a08540c3c9c11226272a07fc2ab0bde08ac1a78251039e3ef4109856303c23c3c11480ff0aca15ec2ac418385724d8a08bc6750ca6045a0bfc8a321b105ee0488e0482f337940c1832c82ef05dc45d802a82ef495407080e31875037e41383568017002c06f40cd801603320bac00b04810586005816082e7002c388417180164dd20b6c00b0925059e005937682cb002c524415f80162bba0abc00b1471055600589f882a3002c50d414b8016257a0a4c00b1331051e00589c8828b002c4df41438016276209fc00b136904f600589a68277002c28841378016290a099c00b15d104c60058a588257002c4ee412380162b3a089c00b169d04160058a5681f3002c57a40ef80162bea076c00b1411035e005850c817b002c51540bb8016298a05cc00b13e102de0058a52812b002c4ea400589620012048c00b0a2501ee2ca807b28dd00260058412800b001400484d28113002c19c40738036211a036c00b14fa01b43f28fb1012229c404485eb129e01cc31286c513c102460448eb700e50226005809114e629fc53e808914ea02545388f0d14f63f5c3fb8f630d9629bc056c72b01dd02560058a7d1ef63df463b921714dd02460058a7f14fa022453a90c30cca29ec7868cd114e1022653f800b153229f2039ca75011229bc043807314e102260058a7d20d6190c06340878b960f8422d82810ba6029400c4073801629d453e821b18ee02443218e7080db3fd43959165228e0134537921714e501560398055069e032a02ac00b046217bc23284630b961f1c1f28123188e0cbc844806d04a20154702900320f214bc7fc829d037615e2036c7c7046217bc34780bd1faa0a64106800b26660ce403683b703dd01ce2f785cb082e1064308890928d1013e33992d506e21dfa020c00b0a2200d69a7803526d6002c16189130a26010490b804f00e6011c3f287f11d661d640438a9316a251c45714087a292518c561407380162b845df8b4f175e2a443378574809f002c28982c312261eac0b2877f0ce600662e585ed0031010690b804f00e6011c3f683db00822f7c551946b15e101ce005804117c5013e005940d07b651243cf87a10fde011c57d8ab528d62fc2023cc770d3d010600583db015a33445778bdd28d62a8201ac2c3122604e2016c67500b20252005d157001500663f381db0261002e00c800b001a3ea200cc00b001a48ec04385230a4a02dc06b400b806a054400580410226016a005c041005a00d400592470032272a020c65906661a1a016c041008e00b43578035248e006602780b91d6211d432c8675066e223407c8018809f13dc33a84750cb248ec446819301f2) (ReplayFast.packedGroup 6 0x145c009940f0fce0f8405280190b06053a01ed0f3018d005e2d38077002d008601e814a802f4124490400f96b237b2004cde50eca06bc12e81188007008400b800f008e002404387eb0e76010c5058003006e071c04640438012003c04387e51d66005c02380f728c6015a001c021001e005c0014021801e0084013c0d701950086007800900560a0418b80870fca3ec4010833b04361eac0ab8009010e1f947d888511422069451f4021802e002450180270325003e0048017001e0a040158021062e0c544898a0500a61eac60489fe8043003c004802b0502008418b83151226284c02987ab00850086004800f05020cec040400f8042019c004800f06820132040d181221d019e010808b0b8e3b0c90b838306ee00240078a0d0b8245943f6877107e602040ab82c90596019a045c0210012029c39587e51d66022c6688fd70282055a045c009002e27f4323805700410206004801713fa191c0ad8057a42a284a010ca1d0012005c5058647060a015c52a872b0fd61cec8d98021038e00243aa833b13f63fe439e808a80af005c5058305057200243238037242e071c51682d1270a41c2023c0090c8e19145014017802e032a017c68d0a45005e00b82c3025900961618655008a046c06b4017801202440d8813b008a148c6f38331006a485c2128159008e055c3f28fb11a3500460d8817a801304c40a886690682002405b8533002204dc324801702ca00949dc80bc804b11ac09883410cd2172c01787fb0ff23f9c3c49017001e13947a884b507260bdc39a8105112e1f6c0ab857b0bda116c1f0837319ca1f142254017802204dc0a880170caa0b0c012802f0fee3dcc33a8099004f1eac4288156804b02f4008813702a204c41a080a3001d00460a8802503d20042012c151004a00bc3fb8f7300ae05942918425281a055a012c151004a004600880ec804b0b0c012891308de0592012c0bd02a204c41a0842b001d002601280b902a204c41a085c7004e03b432a82c3005e1ffc3ac8ec3006e16240e880090f8e0d7c18180971f060204200857307820eac2478f370211025e01281510b8e00bc01b80b900121f1c2f782310ffe1d64098834106c20a7c13c904927dd002609881510cd205548e9800907ad00bea318130804f02e409883410cd20c1475c8155005e078481b8745004d00be2f782310b8e04c421481050bba0a2c14f93ef015209e2013c13106821d4c1af40258b72005e076815100233334098400988520022003c00719b6025c161801715ee00444898ac9016a19a48614017800e336c04b8933004a29942e182c30caa3fd43f68771002e19d4489877f01322bac213886d15c64e0456d8543102e1eba00bccdb004a025c003893314ca3fd43f28fb115a21fc43ac87ef0d9e1fb439385c3114a22845788fe1286230242cf944b002e14ac29684e720020c241528362804b025c161800709122a6402687f7068200945638913158900963228cd108da0434a318ac3159a3c345634007884e001c05d819706a603bc19d800d269e00540ac82a902bd001e0918097004a001c140801101de057c1a094630fee1ff47b986cf22ee04cc01381591249009e14080351d25009604b82c3000e057c19d835301de048c333801128c600bc5fc87fd053e0c0c3679177026600ac18c8035004a474c01382ed01f319cc2c280fa804f474c11c81f303e200740318d351e2633f2012c0271c0206740124027832206240834007812e1ddc07781270586195433a891301f21dfc04c813b026605ac23d847d02f205f40038026832f436404b4121824237920b3c1670efe0c4c034407da33601f4a23406f8a3601ba0aec6710735034634280d0821705bc085414f8b960682068c67f029d00e6322869d0fde1b3c29584ed0a5a1fc43ac836106be08140688038825b244c09d40d3825a012a064c0d3012101761a087f90ffe1d143ac82fb06ba078414f8fbc800f1204006893326d604ec00d816f0676439c2368c350146176c003861902ba1e8436787ff09d6408c296875908a601741b08c4b1a5a1bac22b405d82de06440c489291aae368472c805d0192080a0bec31926e206147484179801a0b0c0bc8f4082d711b405185db027a1e843d59023027d01de03b827e8263015c09840d3864a1eaa052c45b0149033e33c82750ca6152c0374057819e19c42f5821b0502383432980b702aa05440b580ed060a0ae420a80b90b9a18ec1ea817d0c6622c402b809101a505f623484750a060a6c0b2416b9c1a05540f386710bd601143bf8249017a11a434180b882d3125c19b415782ae05a40b58a2f01ee021c51d87e504360a047d8802b1d7a0c5c50f83d50b960e620b5c1690cea11d43bf8a01141e055c182910f0fe21d641af833b06820a0451d416982d2014e029828082d3055c5188169242a28ea0b4c1570c2e190c3228647146a28bc50085b905862794489821b0b12065c51d8f3b0e6a40bc51b415b922603da0a0cf0d143103de04387e51d6606c409d80f71e1a130a07bc6af015b14947004087a28e1cac51f910f1fea280c2dc89e6809b1224662403d815a021c01e804d1556290405a403d815a00f404384890fee25841a38006807312243d4852d0776066438c8645228e43b466a87eb08ae1d8c3bd848b0db24c1c01c817c807b00f4056c0ad019f))) (q (q (ReplayFast.packedGroup 6 0x33406f40019e9a0084002816f001a00bc00d803701b64ecc0b88d35247a0b0c994819104ae000200dc00d000a03741619329003500de702802f801a336c020402980424474010800d065600a46f480db113a01c2014c00d000a06c42a2402380821d92010c0230b5e008445f807a804300840028da6804716d42d788ee804300142da85af11de02cc2d7823504620b0c69a8929252e0e7c626401b90de0ad200cc5250f56024200bc62b0c62059a008cc850005001600280171f5205b400c8525000a005c008873d02c10066338813b02e6194ca23863305b2152a008c0170006447c00887ce802f00447038005001a1954048813b02e6172c0888019120e05cc09d86931be2087c28f801701ba1efa00cc005027602440b6865505b218cc48980d10ce2503c28f401782c2147a008c01124a205347a280050a5e04ec24f80b080230244002c00524a200140088019244e006c00b81a30a3e092c00c80110036489c00b81a3000a147c2f6800d11ee31cc01085cd049e121c98f402185c20b6c2f6890b261a026c04e810f01f2007c00e8065074e0d5200cc017001a19d415b80610ea1005e001911f00e5004600280110eee000c88f812e8023489c66d8010800b381400285cb0a5e47940eb401180e6000a002c005223e000c0d88072800b38140a6800d1e8a0044002803f0cea0124006814d007e19d432a89010cea0534006865518ea1db473981890ee9001600d8011029a3d14006816f0fae0014041852f089900160bb9227029a3d1417382e1187214bc0db8e59089a03146898da11d463a9c6ab8e21005208f407580050dca3a7404982331d3100460a6801b001a19540c8818b11ee0a0417382db006e004408a80210a3e05dc00c80171fee14bc9fb40218cea01640794011801a0b840c58655004603d400c85190cea01642b587250b0a004200cc00d05c20b6c0c882810caa147c0bb85ed002e4974297844b074e4a1c2c28690802f16d41974015875e001a008cca3074a0f1c348400b8042005c0018011025600540a5800b005e109c1a680190072149478681431f1e1fec07280e9027900e600b8fa88033008405080110256005c001802f084e0d3400a800b028e148c00c8b75264a04f2017c017002204e401d8039005d00ee010801101fe04aa01cc231002a002c0508021002e000c008812b0b8e1f1c1a3816b028a04940b4843d0a4900be1188021005e04fc3d58021027a005400580a1002e000c008812b264e43940a284e3022d00be00a800b0042005c008812b084214940558ef10289006600b80110a4e3ea200bc021002204ac00a814b002e109c2f2834522921fec398903d03c2052443b8018802f005400580210142005c1619329069e05640a4931b04620084008812b0682220c2ed816b027a1e840a2882707aa25c40738146803310a40a14017802a00840a5805b002204ac0a48389060a0ae4a31842704620d3c02e401199b6004400a808901b1004600a800b0042005c0a386710efe336c00181b10022047c4488d8e802f1ddc01080150016005c09f851721f5005e00186550042005400580a10586011408d81b1027a0514008833f08aa37aca268050802b005401085cd005e04ac2f583970ce2336c008821b048a005c00181b1051e025402d88e3028e006428b813b271204fa017c015004208ac01c8259117a1eac21e813d0e6a050c33285dd014200bc7b781471226051201cc021027e178c00a86af014214940178b811eee052402d946306820c1415c87570ff20dac39d810b0305005601087d70256028401781471f5200843eb812b002a052402d866928c60d0418282b90eae1fe40a2874505fa1dd2017c22b0042512409f88bd0f560f5409e8f7516ea17941a38427265e000a010c0390042028401781ab009900e654c8020805f0084050804d091233441a087f7131e3f5c7868996804300ec0238021005e00f4005402f808600ec023802103620b0c32a8039015a3804017881a808700ec0238021058626a46048042804306c4001815d0022002c010833f22be37ac028c351084d011e01d8047008a24cc4b08ff50fca3ec42e182c3001601444e5943101d226da028c913017e30344e0404799b626a48b287e51f6200ec161905b008743b40c3403d831e436201dc03b0006016c01e80c1002100e605081b100a2047400180ad1c0200e412c85231226270201ec03b0006016c060899a8077016c323803d045600ec66d8051133604a418280470fd61fc4021873b0eb201648d9818306ba071c081829f006e4f2402981b90a620242029ccdb066e06e2023d10f00b5010e18287eb0fe21cec3ac91b306ba071c14f9312807b336c02d89610c8e027c3f5873b007a275c01b81c7268500f63f5873b01a900ee02d86470456336c4e5803d0086276c01d87348087336c115803d136e0144213807f133500f63d58c09135100ee4e589b71e763b0c4eb85bb1ce1009e191813b12260324290402590de302c30940138b9a089c02a82ab1212223c01d838d27dd004600880030502004c0898351024614040a440198fae033c01282b6802700443eb85210ce200ac00980cf08ea012403740138436029c00885bb0c8619c400c80130b96009a00ccb4910da02d2009c69d0fde1fc43678759007900463eb80130a3a0042009c7d70a3a) (ReplayFast.packedGroup 4 0x25aa004c00f000e001400080c3036234d46408008800f003c00280010066054c2ec81b10caa0b0c9008185004a1e4c7a2861b000e225403a400f81c6400c3b78031000a000406181b11a6a18f4004c00d04ae0052002c0011fbe0004078814d022a505416189130362060492e8d351e8a14bc328844d000e01d40f88585009d000e0008003063200aa001ce05000200147028003001200040ca822b0026438c12c90850022006400740118c6e18c40008dc91e610026702800100be001618f80191c0d00060008005036205fc0064005800a00040358fa8800b002400085cd0042004400e800d000601dc0028523003e2462002c0050bd6048400083970502001412a83150eca024409d89132201004600e801b0012008400680031232148c1ab80590cea005c2658010803f0d5c3db801701a5002600080050bde07940048908803b4d3c000401b8002008400285eb0b02002427a809080030014000801b001a336c011801d0276006c0108171032200040028a88803b006c006802102e2064466d8001000a00d4544401b9f52000c0008029004200140448171058606c403487651226006c0484001800200a40108171113a22fc03880dd04f2018c032808905863ea4001800500d2244c00d809b003e00741c581d902ea2c0c176401ba202)) (q (ReplayFast.packedGroup 2 0x1c0b182c30caa001402f831f0632002416b802d009601640318793020217bc15780ae801300240028e0680130014000805f063e04d43d58091000a3812003c005000619c4002800100be0c646c1400580020bac0008005001e001c00480e1018606c469a800d02fe063415a82c305da17bc14e8f0f21de) (q (ReplayFast.packedGroup 1 0x1c00680030ce2000414087d70ca60cec192853f004e03f403c808f211601f2004c005000e003400186710bd600042e680850502194c41c40078002) (ReplayFast.packedGroup 0 0x5800500da001c0048089000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29539 : (runProg 6 (evenMask 217) (s29539,get4 s29539 0) p29539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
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
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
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
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h45 h46 h47 h64 h78 h91 h93 h96 h109 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s29539 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z4941,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5990 u30 30),Z1957,Z1957⟩,⟨(R u120 Z2895 120),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4185,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,Z5127,Z1160,Z1160⟩,⟨Z2136,(R Z6410 u30 30),Z2136,Z2136⟩,⟨(R u124 Z3088 124),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z436,Z4582,Z436,Z436⟩,⟨Z1367,(R Z5318 u91 91),Z1367,Z1367⟩,⟨(R Z2290 u112 112),(R Z6796 u30 30),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3422⟩,⟨⟨Z733,(R Z4790 u78 78),Z733,Z733⟩,⟨Z1744,Z5662,Z1744,Z1744⟩,⟨(R u120 Z2693 120),(R Z7173 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4012 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z4992,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R (R Z7561 u46 46) u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z301,Z4249,Z301,Z301⟩,⟨Z1183,Z5163,Z1183,Z1183⟩,⟨Z2181,(R Z6494 u30 30),Z2181,Z2181⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨Z514,Z4690,Z514,Z514⟩,⟨(R u93 Z1484 93),Z5381,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6917 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3527⟩,⟨⟨Z752,(R (R Z4842 u78 78) u112 112),Z752,Z752⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7287 u46 46) u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4052,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u30 30),Z5016,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2020,Z6242,Z2020,Z2020⟩,⟨Z2946,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z332,Z4310,Z332,Z332⟩,⟨(R u57 Z1251 57),(R Z5210 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,Z6634,Z2221,Z2221⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4744 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1560 32),(R Z5452 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2560,(R Z6979 u47 47),Z2560,Z2560⟩,Z3572⟩,⟨⟨(R u65 Z849 65),(R Z4867 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R Z5754 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4130 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,Z5068,Z1125,Z1125⟩,⟨(R u120 Z2066 120),(R Z6330 u16 16),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2982 121),(R (R Z7693 u30 30) u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4480,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,Z5266,Z1326,Z1326⟩,⟨Z2241,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2241,Z2241⟩,Z3372⟩,⟨⟨(R u93 Z637 93),(R Z4767 u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5475 u91 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2623,(R Z7068 u16 16),Z2623,Z2623⟩,Z3637⟩,⟨⟨Z917,(R Z4906 u91 91),Z917,Z917⟩,⟨(R u117 Z1900 117),Z5810,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),(R (R Z7441 u16 16) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3980 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z4950,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,(R Z6018 u47 47),Z1963,Z1963⟩,⟨(R u120 Z2904 120),Z7490,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z225,Z4190,Z225,Z225⟩,⟨Z1164,Z5132,Z1164,Z1164⟩,⟨(R Z2159 u46 46),Z6430,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3098 124),Z7769,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z462,(R Z4596 u112 112),Z462,Z462⟩,⟨(R u32 Z1399 32),(R Z5326 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6844 u30 30) u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z737,(R Z4797 u78 78),Z737,Z737⟩,⟨Z1760,Z5667,Z1760,Z1760⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7193 u16 16),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4023 u78 78) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z4997,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2000,(R (R Z6166 u64 64) u128 128),Z2000,Z2000⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7575 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z306,(R Z4254 u91 91),Z306,Z306⟩,⟨Z1211,(R Z5176 u112 112),Z1211,Z1211⟩,⟨Z2186,(R (R Z6530 u64 64) u128 128),Z2186,Z2186⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z526,Z4706,Z526,Z526⟩,⟨(R (R u93 Z1496 93) u125 125),Z5389,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6939 u16 16),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3534⟩,⟨⟨Z756,(R Z4848 u78 78),Z756,Z756⟩,⟨Z1816,(R Z5718 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2741 117),(R Z7294 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4064 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,Z5027,Z1104,Z1104⟩,⟨Z2025,Z6270,Z2025,Z2025⟩,⟨(R u57 Z2954 57),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4330 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5215 u91 91) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2226,(R (R Z6650 u64 64) u128 128),Z2226,Z2226⟩,Z3323⟩,⟨⟨(R u68 Z580 68),(R Z4750 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,(R (R Z5457 u91 91) u112 112),Z1571,Z1571⟩,⟨Z2582,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2582,Z2582⟩,Z3579⟩,⟨⟨Z877,(R Z4874 u78 78),Z877,Z877⟩,⟨(R u68 Z1857 68),(R Z5769 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7402 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4150,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R Z5081 u112 112),Z1134,Z1134⟩,⟨Z2083,(R (R (R Z6346 u16 16) u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z3012 57),(R (R Z7726 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨Z2249,(R (R Z6747 u64 64) u128 128),Z2249,Z2249⟩,Z3380⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4773 u78 78),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5488 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z7073 u16 16),Z2645,Z2645⟩,Z3647⟩,⟨⟨Z956,Z4912,Z956,Z956⟩,⟨(R u117 Z1913 117),(R Z5845 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z4956 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z7508 u46 46),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z250,Z4210,Z250,Z250⟩,⟨Z1175,Z5146,Z1175,Z1175⟩,⟨Z2166,Z6450,Z2166,Z2166⟩,⟨(R u124 Z3102 124),(R (R Z7791 u46 46) u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z482,Z4618,Z482,Z482⟩,⟨(R u124 Z1436 124),Z5361,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6866 u47 47),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3456⟩,⟨⟨Z741,(R (R Z4804 u78 78) u91 91),Z741,Z741⟩,⟨Z1764,Z5674,Z1764,Z1764⟩,⟨(R u53 Z2721 53),(R (R Z7199 u16 16) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5003,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z2005,Z6190,Z2005,Z2005⟩,⟨(R u121 Z2934 121),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z316,Z4280,Z316,Z316⟩,⟨(R u120 Z1221 120),Z5182,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2198,(R Z6546 u30 30),Z2198,Z2198⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z543 u91 91),(R Z4733 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u93 Z1531 93),Z5411,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2507,(R Z6944 u16 16),Z2507,Z2507⟩,Z3540⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4853 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1825 4),Z5724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7298 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4102,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R Z5041 u112 112),Z1113,Z1113⟩,⟨Z2029,(R Z6294 u16 16),Z2029,Z2029⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7666 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4350 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1310 u30 30),(R Z5221 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2233,Z6666,Z2233,Z2233⟩,Z3339⟩,⟨⟨(R u68 Z587 68),(R Z4756 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u93 Z1594 93),(R Z5463 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2602,(R (R Z7015 u64 64) u128 128),Z2602,Z2602⟩,Z3615⟩,⟨⟨Z899,(R (R Z4887 u78 78) u112 112),Z899,Z899⟩,⟨(R u68 Z1863 68),Z5782,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),(R Z7411 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4165,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1150,(R Z5091 u91 91),Z1150,Z1150⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6366,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7732 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4530,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5284,Z1346,Z1346⟩,⟨(R Z2266 u60 60),(R Z6779 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3386⟩,⟨⟨Z716,(R Z4778 u78 78),Z716,Z716⟩,⟨(R u65 Z1700 65),(R Z5497 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7084,Z2658,Z2658⟩,Z3675⟩,⟨⟨(R Z968 u91 91),Z4919,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,Z5862,Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R (R Z7464 u16 16) u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3992 u78 78) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R Z4961 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R Z6110 u16 16),Z1972,Z1972⟩,⟨(R u57 Z2916 57),(R Z7518 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4234,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,Z5151,Z1179,Z1179⟩,⟨Z2176,Z6474,Z2176,Z2176⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7812 u46 46) u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4670 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u93 Z1476 93),(R Z5366 u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2445,(R Z6886 u16 16),Z2445,Z2445⟩,Z3467⟩,⟨⟨Z746,(R (R Z4811 u78 78) u91 91),Z746,Z746⟩,⟨Z1788,(R Z5691 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨Z2012,(R Z6218 u46 46),Z2012,Z2012⟩,⟨(R u121 Z2942 121),Z7605,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z327,Z4294,Z327,Z327⟩,⟨(R u57 Z1239 57),Z5197,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,Z6578,Z2216,Z2216⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u4 Z548 4),(R Z4739 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5445 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R Z4859 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z5737 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7305 u16 16),Z2753,Z2753⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4118,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,Z5056,Z1118,Z1118⟩,⟨(R Z2055 u56 56),(R (R Z6310 u16 16) u30 30),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2978 121),(R (R Z7682 u46 46) u47 47),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4366 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R Z5251 u112 112),Z1317,Z1317⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,Z3353⟩,⟨⟨Z599,(R (R Z4761 u78 78) u112 112),Z599,Z599⟩,⟨(R u32 Z1611 32),(R Z5468 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2609,Z2609⟩,Z3619⟩,⟨⟨Z913,(R Z4896 u78 78),Z913,Z913⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5800 u112 112),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2789 117),(R (R Z7430 u16 16) u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R Z5096 u91 91),Z1155,Z1155⟩,⟨(R u121 Z2119 121),Z6394,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3037 121),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4552,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨(R u124 Z2276 124),(R Z6784 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3413⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4784 u78 78) u91 91),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1729,(R Z5508 u91 91),Z1729,Z1729⟩,⟨Z2665,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2665,Z2665⟩,Z3689⟩,⟨⟨(R u4 Z976 4),Z4935,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u117 Z2847 117),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3976 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z4942,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨(R u120 Z2897 120),(R (R Z7484 u16 16) u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4186,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z5128,Z1161,Z1161⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨(R u124 Z3092 124),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z440,Z4586,Z440,Z440⟩,⟨Z1394,(R (R Z5320 u91 91) u112 112),Z1394,Z1394⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6803 u47 47),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3424⟩,⟨⟨Z734,(R (R Z4792 u78 78) u112 112),Z734,Z734⟩,⟨Z1746,Z5663,Z1746,Z1746⟩,⟨(R u124 Z2694 124),(R Z7188 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4014 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),Z4993,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1984,Z6142,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z302,Z4250,Z302,Z302⟩,⟨(R u32 Z1184 32),Z5164,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2183,Z6498,Z2183,Z2183⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7837 u46 46) u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z515,Z4692,Z515,Z515⟩,⟨(R u93 Z1485 93),(R Z5383 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6933 u16 16),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3528⟩,⟨⟨Z753,(R Z4843 u78 78),Z753,Z753⟩,⟨Z1813,(R Z5710 u112 112),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4054,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1100 u30 30),Z5019,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2021,Z6250,Z2021,Z2021⟩,⟨(R u57 Z2951 57),(R Z7639 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z333,Z4312,Z333,Z333⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5211 u91 91),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2222,(R Z6638 u46 46),Z2222,Z2222⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z4745 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1561 32),(R Z5453 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2576,(R (R Z6981 u64 64) u128 128),Z2576,Z2576⟩,Z3574⟩,⟨⟨(R u65 Z851 65),(R (R Z4869 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5756,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R (R Z7392 u46 46) u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4142,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,Z5071,Z1126,Z1126⟩,⟨(R u120 Z2068 120),(R (R Z6334 u16 16) u46 46),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2999,(R (R (R Z7696 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),(R Z4486 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z5267,Z1328,Z1328⟩,⟨Z2242,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u93 Z639 93),(R Z4768 u78 78),(R u93 Z639 93),(R u93 Z639 93)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5476 u91 91),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2634,(R Z7069 u16 16),Z2634,Z2634⟩,Z3641⟩,⟨⟨Z935,Z4909,Z935,Z935⟩,⟨(R u117 Z1903 117),Z5816,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3982 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4951,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R (R Z6026 u64 64) u128 128),Z1965,Z1965⟩,⟨(R (R u120 Z2906 120) u128 128),Z7494,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z228,(R Z4194 u91 91),Z228,Z228⟩,⟨Z1165,Z5137,Z1165,Z1165⟩,⟨(R Z2161 u46 46),(R Z6438 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7771,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z464,Z4598,Z464,Z464⟩,⟨(R u32 Z1400 32),Z5353,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2391,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2391,Z2391⟩,Z3441⟩,⟨⟨Z738,(R Z4798 u78 78),Z738,Z738⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨(R u124 Z2706 124),(R Z7194 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4024 u78 78) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u93 Z1058 93) 117),Z5000,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R Z2001 u47 47),Z6170,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z307,Z4266,Z307,Z307⟩,⟨(R u120 Z1212 120),(R Z5177 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,(R Z6534 u30 30),Z2187,Z2187⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z532,Z4708,Z532,Z532⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5401 u112 112),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6940 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3536⟩,⟨⟨Z757,(R Z4849 u78 78),Z757,Z757⟩,⟨Z1817,Z5719,Z1817,Z1817⟩,⟨(R u117 Z2742 117),(R Z7295 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4074,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R Z5036 u112 112),Z1105,Z1105⟩,⟨Z2026,Z6274,Z2026,Z2026⟩,⟨(R u57 Z2955 57),(R Z7656 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4332 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5216 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2228,Z6654,Z2228,Z2228⟩,Z3331⟩,⟨⟨(R u68 Z581 68),(R Z4751 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1572,(R Z5458 u91 91),Z1572,Z1572⟩,⟨Z2585,(R Z7005 u46 46),Z2585,Z2585⟩,Z3586⟩,⟨⟨Z882,(R Z4875 u78 78),Z882,Z882⟩,⟨(R u68 Z1859 68),(R Z5772 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7407 u16 16) u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4152,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,Z5082,Z1135,Z1135⟩,⟨(R u57 Z2086 57),Z6350,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),(R (R Z7727 u46 46) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4512,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5276,Z1337,Z1337⟩,⟨Z2253,(R Z6749 u16 16),Z2253,Z2253⟩,Z3382⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4774 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5492 u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R (R Z7078 u16 16) u46 46),Z2646,Z2646⟩,Z3651⟩,⟨⟨(R Z964 u91 91),(R Z4914 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1919 u109 109),(R Z5846 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7457 u16 16) u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3987 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z4957 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z6090 u47 47),Z1969,Z1969⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R Z7511 u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨Z251,Z4214,Z251,Z251⟩,⟨Z1176,Z5147,Z1176,Z1176⟩,⟨Z2169,Z6458,Z2169,Z2169⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4620,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5362,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z6878 u46 46) u47 47),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3458⟩,⟨⟨Z743,(R (R (R Z4806 u78 78) u91 91) u112 112),Z743,Z743⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z7200 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5005 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z6194 u30 30),Z2007,Z2007⟩,⟨(R u121 Z2936 121),(R Z7601 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z317,(R Z4288 u112 112),Z317,Z317⟩,⟨(R u120 Z1224 120),Z5186,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2210 u47 47),(R (R Z6554 u30 30) u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z544 u91 91),(R Z4734 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u93 Z1533 93),Z5417,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3543⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4854 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1827 4),(R Z5732 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7300 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4104,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,Z5045,Z1115,Z1115⟩,⟨Z2030,(R Z6298 u16 16),Z2030,Z2030⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7672 u64 64) u128 128),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4352 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),Z5247,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2234,(R (R Z6670 u64 64) u128 128),Z2234,Z2234⟩,Z3341⟩,⟨⟨(R u68 Z589 68),(R Z4757 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u93 Z1595 93),(R Z5464 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2605,(R (R Z7021 u64 64) u128 128),Z2605,Z2605⟩,Z3616⟩,⟨⟨Z901,(R (R Z4888 u78 78) u112 112),Z901,Z901⟩,⟨(R u68 Z1864 68),Z5788,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),(R Z7412 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4166,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R Z5092 u91 91),Z1151,Z1151⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6374,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7737 u30 30) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4536,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R Z5293 u112 112),Z1347,Z1347⟩,⟨(R Z2267 u60 60),(R Z6780 u16 16),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3388⟩,⟨⟨Z717,(R Z4779 u78 78),Z717,Z717⟩,⟨(R u65 Z1703 65),(R Z5498 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R (R Z7094 u64 64) u128 128),Z2659,Z2659⟩,Z3680⟩,⟨⟨(R Z969 u91 91),Z4920,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),Z5868,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4002 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z4964 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4236,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,Z5156,Z1180,Z1180⟩,⟨Z2177,(R Z6482 u47 47),Z2177,Z2177⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4672 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u93 Z1478 93),Z5372,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2446,(R (R Z6900 u64 64) u128 128),Z2446,Z2446⟩,Z3501⟩,⟨⟨Z747,(R (R Z4812 u78 78) u91 91),Z747,Z747⟩,⟨Z1789,(R Z5692 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R (R Z7253 u30 30) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4047 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨Z2013,(R Z6222 u47 47),Z2013,Z2013⟩,⟨(R u121 Z2943 121),(R (R Z7611 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z328,Z4305,Z328,Z328⟩,⟨(R u57 Z1244 57),Z5198,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R (R Z6598 u64 64) u128 128),Z2217,Z2217⟩,Z3256⟩,⟨⟨(R u4 Z554 4),(R Z4740 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R (R Z5447 u91 91) u112 112),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6968 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩,⟨⟨(R u65 Z840 65),(R (R Z4861 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),Z5742,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4120,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,Z5062,Z1119,Z1119⟩,⟨(R u120 Z2059 120),(R Z6314 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2979 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4368 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1320,Z5257,Z1320,Z1320⟩,⟨Z2238,(R (R Z6685 u64 64) u128 128),Z2238,Z2238⟩,Z3355⟩,⟨⟨(R u45 Z603 45),(R Z4762 u78 78),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5471 u91 91),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2610,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2610,Z2610⟩,Z3620⟩,⟨⟨Z914,(R Z4897 u78 78),Z914,Z914⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5801 u112 112),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2806,(R (R Z7431 u16 16) u47 47),Z2806,Z2806⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4172,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R Z5097 u91 91),Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4564 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,Z5312,Z1363,Z1363⟩,⟨(R u124 Z2278 124),(R Z6787 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3415⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4787 u78 78),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1734,Z5653,Z1734,Z1734⟩,⟨Z2666,(R (R Z7167 u46 46) u47 47),Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u4 Z978 4),Z4936,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,Z5981,Z1952,Z1952⟩,⟨(R u117 Z2848 117),(R Z7474 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3977 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z4943,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R u120 Z2898 120),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u128 128),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4187,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,Z5129,Z1162,Z1162⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨(R u124 Z3093 124),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨(R u32 Z1395 32),(R Z5321 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z6814 u46 46),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3425⟩,⟨⟨Z735,(R Z4793 u78 78),Z735,Z735⟩,⟨Z1749,(R Z5665 u112 112),Z1749,Z1749⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7189 u16 16),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4016 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1039 53),(R Z4995 u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1987,Z6146,Z1987,Z1987⟩,⟨(R u57 Z2926 57),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z303,Z4251,Z303,Z303⟩,⟨(R u32 Z1193 32),(R Z5172 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2184,(R Z6522 u47 47),Z2184,Z2184⟩,⟨Z3204,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨(R u93 Z1487 93),Z5385,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6935 u16 16),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3530⟩,⟨⟨Z754,(R Z4844 u78 78),Z754,Z754⟩,⟨Z1814,Z5715,Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4060,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1101 u30 30),Z5020,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2023,Z6258,Z2023,Z2023⟩,⟨(R u57 Z2952 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,(R Z4322 u91 91),Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5212 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,(R Z6642 u47 47),Z2223,Z2223⟩,(R Z3263 u125 125)⟩,⟨⟨(R u68 Z574 68),(R Z4746 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1562 32),(R Z5454 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2580,(R (R Z6991 u64 64) u128 128),Z2580,Z2580⟩,Z3575⟩,⟨⟨Z859,(R Z4870 u78 78),Z859,Z859⟩,⟨(R u68 Z1853 68),Z5760,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4144,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,Z5072,Z1127,Z1127⟩,⟨(R u120 Z2072 120),(R (R Z6338 u16 16) u47 47),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3010 57),(R (R Z7711 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4490,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z5268,Z1330,Z1330⟩,⟨Z2243,(R (R Z6710 u64 64) u128 128),Z2243,Z2243⟩,Z3375⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4769 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1659,(R Z5479 u91 91),Z1659,Z1659⟩,⟨Z2635,(R Z7070 u16 16),Z2635,Z2635⟩,Z3644⟩,⟨⟨Z938,Z4910,Z938,Z938⟩,⟨(R u117 Z1907 117),(R Z5841 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4954 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7500 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z248,(R Z4196 u91 91),Z248,Z248⟩,⟨Z1169,(R Z5141 u112 112),Z1169,Z1169⟩,⟨Z2163,Z6442,Z2163,Z2163⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7775 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z466,Z4614,Z466,Z466⟩,⟨(R Z1418 u60 60),Z5354,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6852 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3446⟩,⟨⟨Z739,(R (R Z4801 u78 78) u91 91),Z739,Z739⟩,⟨Z1762,Z5671,Z1762,Z1762⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7195 u16 16),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z5001,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2003 u47 47),(R Z6174 u16 16),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2932 121),Z7580,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z310,Z4270,Z310,Z310⟩,⟨(R u120 Z1215 120),Z5178,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2188,(R Z6538 u30 30),Z2188,Z2188⟩,⟨(R Z3209 u125 125),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z540 u91 91),Z4730,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5402 u112 112),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z6942 u16 16) u46 46),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3538⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4850 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7296 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4096 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R Z5037 u112 112),Z1108,Z1108⟩,⟨Z2027,(R Z6282 u47 47),Z2027,Z2027⟩,⟨(R u57 Z2956 57),(R Z7657 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4334 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5217 u91 91),Z1288,Z1288⟩,⟨Z2230,(R Z6658 u46 46),Z2230,Z2230⟩,Z3333⟩,⟨⟨(R u68 Z583 68),(R Z4752 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1573,(R Z5459 u91 91),Z1573,Z1573⟩,⟨Z2598,(R Z7006 u47 47),Z2598,Z2598⟩,Z3613⟩,⟨⟨Z895,(R (R Z4883 u78 78) u112 112),Z895,Z895⟩,⟨(R u68 Z1860 68),(R Z5773 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7408 u16 16) u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4154,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,Z5087,Z1137,Z1137⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6358,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z3014 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4516,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z5278 u112 112),Z1338,Z1338⟩,⟨Z2255,(R Z6760 u46 46),Z2255,Z2255⟩,Z3384⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4775 u78 78),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5493 u91 91) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R (R Z7079 u16 16) u47 47),Z2648,Z2648⟩,Z3671⟩,⟨⟨Z966,Z4915,Z966,Z966⟩,⟨Z1924,(R Z5852 u112 112),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7458 u16 16) u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3988 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R (R Z6098 u64 64) u128 128),Z1970,Z1970⟩,⟨(R (R u120 Z2911 120) u128 128),Z7514,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z264,Z4218,Z264,Z264⟩,⟨Z1177,Z5148,Z1177,Z1177⟩,⟨Z2173,Z6466,Z2173,Z2173⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4666 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u93 Z1474 93),Z5363,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3462⟩,⟨⟨Z744,(R (R Z4807 u78 78) u91 91),Z744,Z744⟩,⟨Z1782,Z5678,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5006,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z2008,Z6198,Z2008,Z2008⟩,⟨(R u121 Z2937 121),(R Z7602 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z322,Z4290,Z322,Z322⟩,⟨(R Z1229 u96 96),Z5192,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2212 u47 47),(R Z6562 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z545 u91 91),(R Z4735 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u93 Z1535 93),(R Z5443 u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6958 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4857 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1828 4),(R Z5733 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R (R Z7303 u16 16) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4114,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,Z5046,Z1116,Z1116⟩,⟨Z2032,(R Z6302 u16 16),Z2032,Z2032⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7677 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4362 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),Z5248,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2235,(R Z6674 u46 46),Z2235,Z2235⟩,Z3351⟩,⟨⟨(R u68 Z590 68),(R Z4758 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1599,(R (R Z5466 u91 91) u112 112),Z1599,Z1599⟩,⟨Z2607,(R (R Z7030 u64 64) u128 128),Z2607,Z2607⟩,Z3617⟩,⟨⟨Z908,(R Z4892 u78 78),Z908,Z908⟩,⟨Z1871,(R Z5796 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R (R Z7419 u16 16) u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4167,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,(R Z5093 u91 91),Z1153,Z1153⟩,⟨(R u121 Z2112 121),Z6382,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4546,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5296 u112 112),Z1349,Z1349⟩,⟨Z2270,(R Z6781 u16 16),Z2270,Z2270⟩,Z3390⟩,⟨⟨Z719,(R Z4782 u78 78),Z719,Z719⟩,⟨Z1706,(R Z5501 u91 91),Z1706,Z1706⟩,⟨Z2660,(R (R Z7117 u64 64) u128 128),Z2660,Z2660⟩,Z3684⟩,⟨⟨Z970,Z4927,Z970,Z970⟩,⟨(R Z1948 u46 46),Z5966,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7468 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4004 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z4965 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R Z6129 u30 30),Z1974,Z1974⟩,⟨(R u57 Z2918 57),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4246,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R Z5158 u112 112),Z1181,Z1181⟩,⟨Z2178,(R (R Z6490 u64 64) u128 128),Z2178,Z2178⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R Z7827 u46 46) u47 47),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4674,Z493,Z493⟩,⟨(R u93 Z1479 93),Z5373,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2447,(R Z6902 u16 16),Z2447,Z2447⟩,Z3503⟩,⟨⟨Z750,(R Z4839 u78 78),Z750,Z750⟩,⟨Z1790,Z5697,Z1790,Z1790⟩,⟨(R u53 Z2731 53),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z5014 u112 112),Z1088,Z1088⟩,⟨Z2014,(R Z6234 u16 16),Z2014,Z2014⟩,⟨(R u121 Z2944 121),(R (R Z7627 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z329,Z4306,Z329,Z329⟩,⟨(R u57 Z1245 57),Z5199,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R (R Z6626 u64 64) u128 128),Z2219,Z2219⟩,Z3257⟩,⟨⟨(R u4 Z555 4),(R Z4741 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1558 32),(R Z5448 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3568⟩,⟨⟨(R u65 Z843 65),(R Z4863 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),Z5746,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4122,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,(R Z5066 u112 112),Z1122,Z1122⟩,⟨Z2060,(R Z6322 u16 16),Z2060,Z2060⟩,⟨(R u121 Z2980 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4474,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,(R Z5261 u112 112),Z1322,Z1322⟩,⟨Z2239,(R (R Z6686 u64 64) u128 128),Z2239,Z2239⟩,Z3357⟩,⟨⟨(R u45 Z606 45),(R Z4763 u78 78),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5472 u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2611,(R (R Z7036 u64 64) u128 128),Z2611,Z2611⟩,Z3633⟩,⟨⟨Z915,(R Z4903 u78 78),Z915,Z915⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5805,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2817 53),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4182,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R Z5100 u91 91),Z1157,Z1157⟩,⟨(R u121 Z2125 121),Z6402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3086 124),(R (R Z7759 u30 30) u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4566,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,(R Z5315 u91 91),Z1364,Z1364⟩,⟨(R u124 Z2282 124),(R (R Z6789 u16 16) u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3417⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4788 u78 78),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1736,(R Z5656 u112 112),Z1736,Z1736⟩,⟨Z2670,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2670,Z2670⟩,Z3692⟩,⟨⟨(R u4 Z980 4),(R Z4937 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨(R u120 Z2891 120),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3978 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z4945 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨(R u120 Z2901 120),(R (R (R (R Z7487 u16 16) u47 47) u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4188,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R Z5131 u112 112),Z1163,Z1163⟩,⟨(R Z2157 u46 46),Z6426,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3094 124),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z461,(R Z4594 u112 112),Z461,Z461⟩,⟨Z1396,(R Z5325 u91 91),Z1396,Z1396⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6828 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3427⟩,⟨⟨Z736,(R Z4794 u78 78),Z736,Z736⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u120 Z2698 120),(R Z7191 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4021 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z4996,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1998 u47 47),(R Z6158 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),(R Z7574 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,Z4252,Z304,Z304⟩,⟨(R Z1205 u56 56),(R Z5173 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2185,(R (R Z6529 u64 64) u128 128),Z2185,Z2185⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7843 u46 46) u47 47),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z523,Z4704,Z523,Z523⟩,⟨(R (R u93 Z1495 93) u125 125),Z5388,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2453 u109 109),(R Z6937 u16 16),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3531⟩,⟨⟨Z755,(R Z4847 u78 78),Z755,Z755⟩,⟨Z1815,Z5716,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z7293 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4062 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R Z5022 u112 112),Z1103,Z1103⟩,⟨Z2024,Z6266,Z2024,Z2024⟩,⟨(R u57 Z2953 57),(R (R Z7648 u30 30) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4326 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5213 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,Z3317⟩,⟨⟨(R u68 Z577 68),(R Z4749 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1563 32),(R Z5455 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2581,(R (R Z6997 u30 30) u46 46),Z2581,Z2581⟩,Z3577⟩,⟨⟨Z864,(R Z4871 u78 78),Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z5768 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7401 u16 16) u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4146,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,Z5079,Z1129,Z1129⟩,⟨(R Z2078 u112 112),(R Z6342 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),(R (R Z7717 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨Z1331,(R Z5270 u112 112),Z1331,Z1331⟩,⟨Z2247,(R Z6716 u16 16),Z2247,Z2247⟩,Z3376⟩,⟨⟨Z657,(R Z4772 u78 78),Z657,Z657⟩,⟨(R u1 Z1663 1),(R Z5480 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R (R Z7072 u16 16) u30 30),Z2639,Z2639⟩,Z3645⟩,⟨⟨Z942,Z4911,Z942,Z942⟩,⟨(R u117 Z1909 117),(R Z5842 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),(R (R (R Z7450 u16 16) u30 30) u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3985 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4955 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,Z6066,Z1967,Z1967⟩,⟨(R u120 Z2908 120),(R Z7502 u30 30),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z249,Z4206,Z249,Z249⟩,⟨Z1172,Z5142,Z1172,Z1172⟩,⟨Z2164,(R (R Z6446 u64 64) u128 128),Z2164,Z2164⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7790 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z476,Z4616,Z476,Z476⟩,⟨(R u124 Z1435 124),(R Z5356 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z6855 u64 64) u128 128),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3451⟩,⟨⟨Z740,(R (R Z4802 u78 78) u91 91),Z740,Z740⟩,⟨Z1763,(R Z5673 u112 112),Z1763,Z1763⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R Z7198 u16 16) u46 46),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4031 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5002,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,Z6186,Z2004,Z2004⟩,⟨(R u121 Z2933 121),Z7586,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z315,Z4274,Z315,Z315⟩,⟨(R u120 Z1218 120),Z5181,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,(R Z6542 u30 30),Z2189,Z2189⟩,Z3211⟩,⟨⟨Z541,Z4732,Z541,Z541⟩,⟨(R (R u93 Z1499 93) u125 125),Z5407,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6943 u16 16) u47 47),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3539⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4852 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1822 4),Z5723,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R (R Z7297 u16 16) u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4100,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1110,(R Z5040 u112 112),Z1110,Z1110⟩,⟨Z2028,Z6286,Z2028,Z2028⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7659 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4346 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5220 u91 91),Z1302,Z1302⟩,⟨Z2232,(R Z6662 u47 47),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R u68 Z586 68),(R (R Z4753 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u93 Z1593 93),(R Z5462 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2599,(R (R Z7008 u64 64) u128 128),Z2599,Z2599⟩,Z3614⟩,⟨⟨Z897,(R (R Z4884 u78 78) u112 112),Z897,Z897⟩,⟨(R u68 Z1862 68),Z5778,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),(R (R (R Z7410 u16 16) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩⟩,⟨⟨⟨Z175,Z4156,Z175,Z175⟩,⟨Z1146,(R Z5090 u91 91),Z1146,Z1146⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6362 u30 30),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z3015 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4520,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5283,Z1339,Z1339⟩,⟨Z2264,(R Z6764 u16 16),Z2264,Z2264⟩,Z3385⟩,⟨⟨Z705,(R (R Z4777 u78 78) u112 112),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5494 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R (R (R Z7081 u16 16) u64 64) u128 128),Z2649,Z2649⟩,Z3674⟩,⟨⟨(R Z967 u91 91),Z4916,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1931,Z5856,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4960 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6106,Z1971,Z1971⟩,⟨(R u57 Z2914 57),Z7515,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4230,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R Z5150 u112 112),Z1178,Z1178⟩,⟨Z2175,Z6470,Z2175,Z2175⟩,⟨Z3158,(R (R Z7796 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z490,(R Z4668 u112 112),Z490,Z490⟩,⟨(R u93 Z1475 93),Z5364,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2444,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2444,Z2444⟩,Z3465⟩,⟨⟨Z745,(R (R Z4808 u78 78) u91 91),Z745,Z745⟩,⟨Z1787,Z5679,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4045 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),Z5007,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u121 Z2938 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z323,Z4291,Z323,Z323⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨Z2213,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2213,Z2213⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z546,(R (R Z4736 u78 78) u91 91),Z546,Z546⟩,⟨Z1544,(R Z5444 u91 91),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6961 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3563⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4858 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1831 4),(R Z5736 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7304 u16 16) u47 47),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4116,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1117,Z5049,Z1117,Z1117⟩,⟨(R Z2053 u56 56),(R Z6306 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2977 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4364 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,Z5249,Z1315,Z1315⟩,⟨Z2236,(R Z6678 u47 47),Z2236,Z2236⟩,Z3352⟩,⟨⟨(R u68 Z592 68),(R Z4759 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5467 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2608,(R (R Z7031 u46 46) u47 47),Z2608,Z2608⟩,Z3618⟩,⟨⟨Z911,(R Z4893 u78 78),Z911,Z911⟩,⟨(R u53 Z1874 53),(R Z5797 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),(R (R (R Z7422 u16 16) u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4168,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,(R (R Z5095 u91 91) u112 112),Z1154,Z1154⟩,⟨(R u121 Z2117 121),(R Z6390 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3036 121),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4550,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5297 u112 112),Z1355,Z1355⟩,⟨(R u124 Z2271 124),(R (R Z6783 u16 16) u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3412⟩,⟨⟨Z722,(R Z4783 u78 78),Z722,Z722⟩,⟨Z1712,(R Z5502 u91 91),Z1712,Z1712⟩,⟨Z2661,(R (R Z7133 u30 30) u46 46),Z2661,Z2661⟩,Z3686⟩,⟨⟨(R u4 Z973 4),(R Z4930 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),(R Z5970 u16 16),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R Z7469 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4008 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨Z1976,(R Z6130 u30 30),Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,Z4248,Z281,Z281⟩,⟨Z1182,Z5159,Z1182,Z1182⟩,⟨Z2180,(R Z6493 u30 30),Z2180,Z2180⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨(R u93 Z1481 93),(R Z5375 u112 112),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z6916 u64 64) u128 128),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3505⟩,⟨⟨Z751,(R Z4840 u78 78),Z751,Z751⟩,⟨Z1802,Z5701,Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z7257,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4050,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z2018,Z6238,Z2018,Z2018⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z330,Z4307,Z330,Z330⟩,⟨(R u57 Z1250 57),Z5207,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,Z6630,Z2220,Z2220⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4742 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1559 32),(R Z5449 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6978 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩,⟨⟨(R u65 Z845 65),(R Z4866 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z5752,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4126,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1124,Z5067,Z1124,Z1124⟩,⟨(R u120 Z2062 120),(R Z6326 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2981 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4478,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z5263,Z1325,Z1325⟩,⟨Z2240,(R (R Z6690 u46 46) u47 47),Z2240,Z2240⟩,Z3359⟩,⟨⟨(R Z620 u29 29),(R Z4766 u78 78),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5474 u91 91) u112 112),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2613,(R Z7038 u16 16),Z2613,Z2613⟩,Z3635⟩,⟨⟨Z916,Z4905,Z916,Z916⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5806,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2818 53),(R (R Z7440 u16 16) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4184,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R Z5101 u91 91),Z1158,Z1158⟩,⟨(R Z2131 u109 109),Z6406,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 Z3087 124),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1365,(R Z5316 u91 91),Z1365,Z1365⟩,⟨(R u124 Z2284 124),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3420⟩,⟨⟨Z732,(R Z4789 u78 78),Z732,Z732⟩,⟨Z1743,Z5658,Z1743,Z1743⟩,⟨(R Z2690 u60 60),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3707⟩,⟨⟨(R u4 Z982 4),Z4940,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨(R u120 Z2892 120),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29539 ok29539)
