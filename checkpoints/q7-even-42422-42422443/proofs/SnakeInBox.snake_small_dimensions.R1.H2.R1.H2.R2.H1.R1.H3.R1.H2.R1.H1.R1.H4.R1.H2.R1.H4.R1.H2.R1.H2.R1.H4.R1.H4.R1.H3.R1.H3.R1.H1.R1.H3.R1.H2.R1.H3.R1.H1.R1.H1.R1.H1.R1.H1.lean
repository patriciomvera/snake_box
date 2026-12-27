import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 12482936890) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 1144031961552781398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419363561) (lf 1153011674626949142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812045835) (lf 1106016) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1022435872735952918) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 17181409440) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 11543085084) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 7896134307331279798330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 124809335406672) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 936852088934760504) (lf 3260675) (lf 3260675))) (node (node (lf 12819112087) (lf 113261241024556) (lf 12819112087) (lf 12819112087)) (node (lf 8486466154191170060422) (lf 963883575726997582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 1153011674090078222) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 140751984640088) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 13691191372) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071971074416656582) (lf 9371981937213971415130) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445818464107210014896) (lf 1153049058022850582) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 81000833945388945089052676) (lf 1080962875541815348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936804533563976614036) (lf 7600977391653600460852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 16846127264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 127558114082920) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 983068) (lf 118207768879251) (lf 118207768879251)) (node (lf 174830805049402) (lf 9298122885732774887482) (lf 174830805049402) (lf 174830805049402)) (node (lf 57731139018789) (lf 720657313635139596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 140750240579646) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 837764095133827116) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1080977167783559246) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 140747018584078) (lf 1958091) (lf 1958091)) (lf 3211591))) (node (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 15301640276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298454544) (lf 139646433427552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 990896381961420826) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 1135020364721520718) (lf 5435957263) (lf 5435957263)) (node (lf 12013854871) (lf 1080962874132299828) (lf 12013854871) (lf 12013854871)) (node (lf 14564376776) (lf 1022418282294476848) (lf 14564376776) (lf 14564376776)) (node (lf 141304224653501) (lf 140748494979108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780631) (lf 117653516222492) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 7896134317226884448332) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 846777894411108364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375389) (lf 1153035866567475262) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 94566053740588) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698520779) (lf 1135024762163740756) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 846773496901402644) (lf 8389500973) (lf 8389500973)) (lf 3490133))) (node (node (node (lf 1253511) (lf 94566926450732) (lf 1253511) (lf 1253511)) (node (lf 131953274978448) (lf 126458467762266) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698602707) (lf 1022407284896333838) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 103365905481776) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812111379) (lf 119855693693018) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 8486529193584326639668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820175514) (lf 15235514556) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304358953151) (lf 120958896963632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627475) (lf 131948912312348) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 963882478497087564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243881) (lf 140752253452300) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 972886377472131142) (lf 3309873) (lf 3309873))) (node (node (lf 7046766631) (lf 9371972904725949218860) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849541) (lf 126451891093588) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735143) (lf 990910675210141716) (lf 8523735143) (lf 8523735143)) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 3020251147) (lf 125356808634426) (lf 3020251147) (lf 3020251147)) (node (lf 61029271347279) (lf 9298239994716249522262) (lf 61029271347279) (lf 61029271347279)) (node (lf 141303419363505) (lf 1153022669743390742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11476770955) (lf 16107233392) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741530132) (lf 16107110512) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038939215151126) (lf 124809334964250) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 120959433703492) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 94564442800156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399665325) (lf 927843785873408058) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690018385) (lf 124809066037336) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 140750106329144) (lf 3383707) (lf 3383707))) (node (node (lf 12819062927) (lf 11543511084) (lf 12819062927) (lf 12819062927)) (node (lf 4899528773) (lf 1144027563506171982) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 1153022669206519822) (lf 909355) (lf 909355)) (node (lf 3408193) (lf 140753059414120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 117661569302606) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416623758) (lf 1135026961187274842) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818463007429755056) (lf 990882088310046746) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 918813498284261508) (lf 102262634921989) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 918833286473154612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 17181925536) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 1153012775078117412) (lf 2089211) (lf 2089211))) (node (node (lf 1237139) (lf 98962489376796) (lf 1237139) (lf 1237139)) (node (lf 2089151) (lf 8855419042361449857082) (lf 2089151) (lf 2089151)) (node (lf 130307766132901) (lf 990874390789013516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178773) (lf 140750643232836) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 7896125292435443646508) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 9371972923417646891086) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 990876590349172756) (lf 2056395) (lf 2056395)) (lf 3375437))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 16912449620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 9298240003512342544486) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 1153035864151556122) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 125353251864660) (lf 9731956877) (lf 9731956877)) (node (lf 855785096216887446) (lf 963869282746941492) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311374549144) (lf 124809335144496) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104127525053) (lf 8560118003799113007142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416393365) (lf 139646433132572) (lf 12416393365) (lf 12416393365)) (node (lf 55531042021443) (lf 9298086866831360507980) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 972880883000999948) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195173) (lf 140752253861950) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 963864886311043116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 1135026961187029076) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 990893083023835156) (lf 16175177933) (lf 16175177933)) (lf 3490135))) (node (node (node (lf 1253509) (lf 1135001673158066220) (lf 1253509) (lf 1253509)) (node (lf 3959840803) (lf 139652607492186) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 124809334865934) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 96767761432624) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 139646903238752) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1035926878395613236) (lf 1531963) (lf 1531963)) (node (lf 138553297944780) (lf 1022425980218163268) (lf 138553297944780) (lf 138553297944780)) (node (lf 1153061709118619838) (lf 1153025970023153712) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14698373275) (lf 1080989262411497500) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 8855419052257054507084) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487591464) (lf 1153002877996924942) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424565) (lf 140750776680518) (lf 3424565) (lf 3424565))) (node (node (lf 3825606697) (lf 1144008871808794668) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323589) (lf 138546787582036) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734831) (lf 140747421237268) (lf 17114734831) (lf 17114734831)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 138550948364346) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 9372081014206750490710) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347153) (lf 891795195900248086) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624270987) (lf 16912523388) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 17046683768) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 124806382223408) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023639) (lf 108862389338182) (lf 2023639) (lf 2023639))) (node (node (lf 98966046916740) (lf 13825064988) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916332548268) (lf 102261024522298) (lf 103916332548268) (lf 103916332548268)) (node (lf 193520556769360) (lf 127558584336488) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260681) (lf 1153040264211398712) (lf 3260681) (lf 3260681))) (node (node (lf 104464343318670) (lf 139649520484396) (lf 104464343318670) (lf 104464343318670)) (node (lf 5436416069) (lf 963883578008715342) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 990900779202691086) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3522881))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 126457662455886) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 1080989262411497568) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 1153018271965249562) (lf 974947) (lf 974947))) (node (node (lf 1215980696489771014) (lf 112156629106693) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12819308711) (lf 7896134304032744914996) (lf 12819308711) (lf 12819308711)) (node (lf 53332287332425) (lf 1022424878559035428) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065756268) (lf 1153018272636338212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 102261024309276) (lf 1253401) (lf 1253401)) (node (lf 21475344432) (lf 1080966172667281466) (lf 21475344432) (lf 21475344432)) (node (lf 134705543946405) (lf 936836692819181580) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 118759873036376) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 9371864818334892130348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769540) (lf 9298239990318203011150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 972865490375082004) (lf 7584194661) (lf 7584194661)) (lf 3457359))) (node (node (node (lf 335877) (lf 229383) (lf 335877) (lf 335877)) (node (lf 7583703057) (lf 125358687682646) (lf 7583703057) (lf 7583703057)) (node (lf 941365585509941392) (lf 1144052852273938552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 140752253567002) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 8053751815) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287171734) (lf 8412697181293080428596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12765696389844703002650) (lf 1022424879901212728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9335178535360133824700) (lf 990893084902883376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139161) (lf 1144031961552699420) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 1026932871938080844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 990896381021896716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407))) (node (node (lf 11342766243) (lf 8855419034664868462636) (lf 11342766243) (lf 11342766243)) (node (lf 44535388921869) (lf 131948912312404) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 120958896734228) (lf 15906676909) (lf 15906676909)) (lf 3342681))) (node (node (node (lf 1384593) (lf 13691297868) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 983136) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 124805308383252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549861) (lf 120958628397112) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 125352379449351) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 9372080995515052818484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553297944780) (lf 124807723860036) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304291885296) (lf 936845485825196080) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 156132597514260) (lf 126451891093532) (lf 156132597514260) (lf 156132597514260)) (node (lf 113812943986883) (lf 1135019264605683788) (lf 113812943986883) (lf 113812943986883)) (node (lf 132506789404841) (lf 990876589946519566) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178809) (lf 8560262142076933308496) (lf 3178809) (lf 3178809))) (node (node (lf 11879653543) (lf 117659824472116) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 8855419057754612645974) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 747685509140365334) (lf 17114718415) (lf 17114718415)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 8855464095949909688410) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314353) (lf 1153040261929697302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 17046683655) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 8043618184630142189620) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 124807858618438) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 120960775880792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777027746147745798) (lf 786460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1135011022429913260) (lf 1144016568389894202) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 17181728862) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 140749837156408) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 7600896322462261133356) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 8412697195586731589710) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 972855591146553358) (lf 1941707) (lf 1941707)) (lf 3227973))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 139651802185806) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461298487368) (lf 1144040757645852768) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 679987) (lf 972880883940524058) (lf 679987) (lf 679987))) (node (node (lf 927820697673220230) (lf 1135019265344110668) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577405095) (lf 9371873829932193398836) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769417) (lf 1022418281623388198) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065756268) (lf 140750106165284) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 1080976068271767580) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 9371972912422530613306) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7231862344203410636812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 17181671612) (lf 3293463) (lf 3293463))) (node (node (lf 99517413499043) (lf 9371873825534146887724) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 981902372551442516) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 846766899831537684) (lf 8389501029) (lf 8389501029)) (lf 3375445))) (node (node (node (lf 598041) (lf 11543814188) (lf 598041) (lf 598041)) (node (lf 97318323159184) (lf 138552827412566) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 1022424876948422668) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 140748495519780) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 1080981567373705302) (lf 14027071633) (lf 14027071633)) (node (lf 3825639449) (lf 1035926877187604532) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 124807724630084) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529086) (lf 882808892869345328) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 1080983764853276700) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 1144026463994544204) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1153035863212032012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 140750642462788) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 1080958476085887020) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 1080989262411497556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1153025968144105492) (lf 1957999) (lf 1957999)) (lf 3473755))) (node (node (node (lf 1646761) (lf 14362386518) (lf 1646761) (lf 1646761)) (node (lf 1466531) (lf 131956697071716) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 140752723279892) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 118759873577048) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1144040757645852679) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 8855355991966666555450) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 124809335324742) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249059056) (lf 120958090985520) (lf 17249059056) (lf 17249059056))) (node (node (lf 10805797015) (lf 139646433427484) (lf 10805797015) (lf 10805797015)) (node (lf 127008023044291) (lf 9371981929517390020684) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 972865489972428814) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 140751447769168) (lf 3391803) (lf 3391803))) (node (node (lf 12416524453) (lf 12080578612) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 1026938369496318038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 972865490509299734) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408231))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9371972927815693402198) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 1153012774138593302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812062219) (lf 15301910628) (lf 1812062219) (lf 1812062219)) (node (lf 29140480991253) (lf 15436021862) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 124804636852246) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 120959031050302) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 927836086473162780) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 927843784262795322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 1044959922079203408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 972880885953790008) (lf 3416479) (lf 3416479))) (node (node (lf 12819112079) (lf 11543412780) (lf 12819112079) (lf 12819112079)) (node (lf 8486466157489772093574) (lf 1080977167783460942) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1153012773601722382) (lf 892971) (lf 892971)) (node (lf 3309887) (lf 1153049062452035672) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 138552156323916) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 936862535504150670) (lf 1080983765390327898) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8892402629997261095088) (lf 103364831690778) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81000834017446539126980612) (lf 98964972961844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 918833285667848244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 15235022942) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007707) (lf 17181671584) (lf 1007707) (lf 1007707))) (node (node (lf 1253527) (lf 16912449564) (lf 1253527) (lf 1253527)) (node (lf 1564859) (lf 9371909862027747311674) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280644) (lf 6051198665889813790732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 972885284268736580) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 837764096744439852) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 113257751511118) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1153049057485979662) (lf 1958059) (lf 1958059)) (lf 3227975))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 15435874388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595533) (lf 1144052852273938528) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 1153025968546758682) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1144027563506122759) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 98964100251700) (lf 12819161239) (lf 12819161239)) (node (lf 119311374549144) (lf 124807187660848) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224522429) (lf 6789194543922755797030) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416393367) (lf 125351037141020) (lf 12416393367) (lf 12416393367)) (node (lf 14161633475) (lf 927853679867445324) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 990893082486964236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490077) (lf 990910678028714046) (lf 3490077) (lf 3490077))) (node (node (lf 6641602578041397330052) (lf 1144008871808499756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 1144031961552699476) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 990888684977258516) (lf 7315497005) (lf 7315497005)) (lf 3539285))) (node (node (node (lf 1384583) (lf 1135001672419213317) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 131956025983066) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 1022418280012775438) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 936845490254381104) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812127763) (lf 125353251864672) (lf 1812127763) (lf 1812127763)) (node (lf 12416622761) (lf 8855464075059188760628) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 127558584074344) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358887615) (lf 103365904941104) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14698111123) (lf 138546787385372) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878649892996) (lf 9298122895628379537484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642341) (lf 140746884366348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 1153040265150922822) (lf 3195187) (lf 3195187))) (node (node (lf 3288670245) (lf 8855473077860397006892) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 1144040757645852756) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 1153040261795479572) (lf 7449927759) (lf 7449927759)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 3959775267) (lf 126456320278586) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784527) (lf 9372026971011221946454) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507191877809) (lf 103364160110614) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624254603) (lf 983045) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 138554572243056) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 140752723329050) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089207) (lf 140750643003460) (lf 2089207) (lf 2089207))) (node (node (lf 810731505810817156) (lf 12080021532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 9298086856935755857978) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 1044959922616074328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 990906279579484216) (lf 3178761) (lf 3178761))) (node (node (lf 12819030159) (lf 125355869110316) (lf 12819030159) (lf 12819030159)) (node (lf 5436416071) (lf 8043744299713359953998) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 140750105985038) (lf 811083) (lf 811083)) (node (lf 3440961) (lf 140753058463838) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 119860592590926) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 1144034160576233562) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974965) (lf 990883187821690906) (lf 974965) (lf 974965))) (node (node (lf 918828891447050372) (lf 102263507845178) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 8855355988668131672116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 1022408385884373028) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 6789194542823244169252) (lf 2056411) (lf 2056411))) (node (node (lf 14429642899) (lf 1035926877187244060) (lf 14429642899) (lf 14429642899)) (node (lf 4228325425) (lf 981886981401952314) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644037) (lf 990876589812301836) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195157) (lf 140750777450566) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 918828888426643500) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 9298194954321929224270) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 747685509006147604) (lf 1663147) (lf 1663147)) (lf 3391821))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 17046683732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 9372026979807314968678) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 990910675612794906) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 131948912214021) (lf 10805715087) (lf 10805715087)) (node (lf 1107989974287270054) (lf 963869284357554228) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564262040) (lf 140752723509296) (lf 14564262040) (lf 14564262040)) (node (lf 9445872513900345131228) (lf 140750106181670) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563877013) (lf 981902372551442460) (lf 14563877013) (lf 14563877013)) (node (lf 55531042054213) (lf 9371873843126332932172) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 120958896668684) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227941) (lf 140750239809598) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 9298122878036193493036) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1144034160575987796) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 1153022669609173012) (lf 16175177901) (lf 16175177901)) (lf 3178841))) (node (node (node (lf 1384581) (lf 1144008872278605868) (lf 1384581) (lf 1384581)) (node (lf 3959840787) (lf 15301640288) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 1044959917650018318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564565) (lf 140749300826160) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 139647037456480) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 1080962874669400116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832845004) (lf 1022431477776384068) (lf 14832845004) (lf 14832845004)) (node (lf 1153061709118554302) (lf 1153029268558086192) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 120409073868939) (lf 125352379449372) (lf 120409073868939) (lf 120409073868939)) (node (lf 98530627489893313900199942) (lf 9371927886321861476428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 6124994650483552600078) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 1153049061244076102) (lf 3473717) (lf 3473717))) (node (node (lf 7046832169) (lf 102266661453876) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 139646433427540) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 1153049057888632852) (lf 16175194319) (lf 16175194319)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 139650460008506) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300615) (lf 1026940568519573594) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347121) (lf 1153030366324899862) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11476885643) (lf 16912449543) (lf 11476885643) (lf 11476885643)) (node (lf 134702859493557) (lf 139654889193596) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 124806919094328) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 120960239009872) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 98966248267908) (lf 688156) (lf 98966248267908) (lf 98966248267908)) (node (lf 1135011022429913260) (lf 1080966172667183162) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 17181671523) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 120958627856440) (lf 3293449) (lf 3293449))) (node (node (lf 104464343285902) (lf 8043591158634331406380) (lf 104464343285902) (lf 104464343285902)) (node (lf 5973286981) (lf 9298122896727891165262) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1153030365788028942) (lf 1958125) (lf 1958125)) (lf 3547567))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 131955220676686) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1144039658134208608) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 846777895350632474) (lf 974931) (lf 974931))) (node (node (lf 9961593089371192508422) (lf 112159112298572) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819308695) (lf 927840485727911988) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769429) (lf 124809335046180) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065756268) (lf 990893084097576996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 927853678659469340) (lf 1677910037) (lf 1677910037)) (node (lf 21475295280) (lf 102262635233338) (lf 21475295280) (lf 21475295280)) (node (lf 9003074085041039229124) (lf 120957017620492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 1044953873423073368) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414891845003001860) (lf 7896134299634698403884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 9372026966613175435342) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 120957017686036) (lf 8389533805) (lf 8389533805)) (lf 3211601))) (node (node (node (lf 335889) (lf 1105948) (lf 335889) (lf 335889)) (node (lf 11216124826914660876304) (lf 126458199326806) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823360118928) (lf 124805308317708) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859795) (lf 140747823890458) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 9060679764) (lf 11879456909) (lf 11879456909)) (node (lf 1107989973884518550) (lf 8855419039062914973748) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696389844702937114) (lf 124809335210040) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089087) (lf 8560118009296671146032) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576596) (lf 119853210615836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115941660810297348) (lf 1035940071327039564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1153025967607234572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 8560262135479863541828) (lf 3211559) (lf 3211559))) (node (node (lf 15503532199) (lf 981879284820557868) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 8053850196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 103364025892884) (lf 16980484301) (lf 16980484301)) (lf 3359067))) (node (node (node (lf 1646737) (lf 13825515598) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 16912449632) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 124807187431444) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549813) (lf 140749837697080) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 1144039658604183652) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 918836584202731578) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913244364) (lf 1044959921273897028) (lf 16913244364) (lf 16913244364)) (node (lf 141304291885296) (lf 1153035865627951152) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 156132597514252) (lf 1144040757645852700) (lf 156132597514252) (lf 156132597514252)) (node (lf 118211393167559) (lf 1144026463994642508) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 792721504877281294) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277113) (lf 1153040265822011472) (lf 3277113) (lf 3277113))) (node (node (lf 12416524455) (lf 119858847760436) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 981902374564741206) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 828750302433181718) (lf 1974385) (lf 1974385)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 9371972930014716657754) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 120956346155030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 24740957921293) (lf 17046757502) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996881045) (lf 837768493180338228) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 124808529707088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466033208) (lf 118757993988184) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1252047977019793414) (lf 15301640220) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 138551150149804) (lf 963872581281824826) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859779) (lf 140753059471464) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 936853188714823742) (lf 3244301) (lf 3244301))) (node (node (lf 3422904355) (lf 837764094328520748) (lf 3422904355) (lf 3422904355)) (node (lf 7047159881) (lf 8855419053356566134862) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1153040261392826382) (lf 1941675) (lf 1941675)) (lf 3260741))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 14362001492) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 131949449314400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 120958896783386) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 963883579015348302) (lf 1187857) (lf 1187857)) (node (lf 16577405079) (lf 963869282075836468) (lf 16577405079) (lf 16577405079)) (node (lf 103971162662587912732344344) (lf 1022424878693253158) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 208915598835820) (lf 120957285679140) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893717) (lf 113256140750876) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 9372026955618059157562) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 846773496364531724) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 127555966140510) (lf 3326231) (lf 3326231))) (node (node (lf 125906229436579) (lf 963864884029325356) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521091) (lf 1035945568885194836) (lf 6107521091) (lf 6107521091)) (node (lf 7315693645) (lf 7231862348601457147924) (lf 7315693645) (lf 7315693645)) (lf 3391829))) (node (node (node (lf 598057) (lf 810742499852582956) (lf 598057) (lf 598057)) (node (lf 131953275011240) (lf 139652339056726) (lf 131953275011240) (lf 131953275011240)) (node (lf 5839167571) (lf 124809334849548) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 103365234393126) (lf 2007157) (lf 2007157))) (node (node (lf 14027202705) (lf 117656804851798) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1080962874132398132) (lf 8120639541) (lf 8120639541)) (node (lf 121510733373595) (lf 124808529936464) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902398014) (lf 891816092124102704) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707987) (lf 1144034160575987740) (lf 50031738707987) (lf 50031738707987)) (node (lf 918844288368394372) (lf 8043744298613848326220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 990910674673270796) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375405) (lf 990906280519008326) (lf 3375405) (lf 3375405))) (node (node (lf 2751782949) (lf 1135001672419639340) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 125352379449428) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 990899680093700116) (lf 7584211047) (lf 7584211047)) (lf 3490139))) (node (node (node (lf 7379454317793767374980) (lf 14362402902) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466515) (lf 15301804132) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486509076) (lf 124805308399638) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523817079) (lf 14765490336) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1144046255808168048) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 9298077849736501100602) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 124807858077766) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249042672) (lf 1044956071641022512) (lf 17249042672) (lf 17249042672))) (node (node (lf 10805797007) (lf 1144052852273938460) (lf 10805797007) (lf 10805797007)) (node (lf 127008023109831) (lf 9372026965513663807564) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 120957017636878) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440955) (lf 1153049061915164752) (lf 3440955) (lf 3440955))) (node (node (lf 15637749925) (lf 139650057355316) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 1080981565830070358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 120957017702422) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 3020251171) (lf 119859250413626) (lf 3020251171) (lf 3020251171)) (node (lf 52232238784583) (lf 9371981935014948159574) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507192074417) (lf 846773497035620374) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597722763) (lf 15436128358) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 138553901154406) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 124805308432410) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 140750240350270) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 94563637493788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224218816401005428890) (lf 8412643141396086767674) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 140752723771472) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 120958897029176) (lf 3514795) (lf 3514795))) (node (node (lf 10403111055) (lf 117659287601196) (lf 10403111055) (lf 10403111055)) (node (lf 8486466157489704943750) (lf 113257751412814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 846773496498749454) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 127558113624158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 139651667968076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781587041621250719886) (lf 9298239996915272777818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107209818288) (lf 120957017735194) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 112711552835723) (lf 98964099989511) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 7896125296833490157620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 127558583844968) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007675) (lf 17181179998) (lf 1007675) (lf 1007675))) (node (node (lf 14429659287) (lf 17046683676) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 981886979791339578) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 7231790286609372577804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 120959433932868) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 9371783753541599313964) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 1135020364117311566) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 720658413683654676) (lf 1859787) (lf 1859787)) (lf 3260743))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 16107044948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 9371981942711529554020) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 990899680496353306) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1144027564110495822) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 1144013269855010868) (lf 16577454231) (lf 16577454231)) (node (lf 14564376728) (lf 138001327194160) (lf 14564376728) (lf 14564376728)) (node (lf 139104664527037) (lf 846773498109362214) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14563877015) (lf 131948912214044) (lf 14563877015) (lf 14563877015)) (node (lf 8338874188302428700867) (lf 8855365009061525962828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1153022669072302092) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522845) (lf 1153040264614051902) (lf 3522845) (lf 3522845))) (node (node (lf 8412490009117514285188) (lf 8043744281021662281772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893198019) (lf 119853210615892) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 1153018271562596372) (lf 16175177957) (lf 16175177957)) (lf 3359063))) (node (node (node (lf 1646727) (lf 1135001673023848492) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 14630715482) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022424877082640398) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 972874287273410608) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422773267) (lf 126452897726560) (lf 3422773267) (lf 3422773267)) (node (lf 12416622745) (lf 1026919679140855860) (lf 12416622745) (lf 12416622745)) (node (lf 1126020317460381850) (lf 17181728956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619886) (lf 1044938479454978096) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12550627467) (lf 139646433230876) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1153049057351761932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 120959567380550) (lf 3375413) (lf 3375413))) (node (node (lf 3825541157) (lf 1035922480349102124) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 131949449314388) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 120956211937300) (lf 8523735119) (lf 8523735119)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 131953878499386) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 1135024762164019286) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347177) (lf 140750106050582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403045515) (lf 1089656) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 139654083887216) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 124805576917028) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 972886381901316166) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 12482723868) (lf 83572884127876) (lf 83572884127876)) (node (lf 139100906021037) (lf 9371873833230728282170) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818520) (lf 140751984681048) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211529) (lf 1153035866164822072) (lf 3211529) (lf 3211529))) (node (node (lf 87971266216078) (lf 11543707692) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973286983) (lf 963883576398102606) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1153025967741452302) (lf 811051) (lf 811051)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 13825212494) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 9372081016405773746266) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 846773497304055834) (lf 958547) (lf 958547))) (node (node (lf 918828891648401540) (lf 102262634921991) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819308723) (lf 918833288083767348) (lf 12819308723) (lf 12819308723)) (node (lf 53332287348809) (lf 1022413883442593828) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 846773497975144484) (lf 2056379) (lf 2056379))) (node (node (lf 14429642899) (lf 102260219002908) (lf 14429642899) (lf 14429642899)) (node (lf 175926021652528) (lf 9371927876426256826426) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705812644005) (lf 792721504743063564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 972891881338503248) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 8855355984270085161004) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 9371981930616901648462) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 828750302298963988) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457357))) (node (node (node (lf 1368199) (lf 229381) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 9372081023002843512934) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1153040262198132762) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 131948912214023) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974287270038) (lf 9371909858729212428340) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 140754334122032) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 140752253665318) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416458905) (lf 117654187327516) (lf 12416458905) (lf 12416458905)) (node (lf 55531042086981) (lf 963882476215369804) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 103363489021964) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 1153049060707205182) (lf 3260709) (lf 3260709))) (node (node (lf 1324080283297005574) (lf 9371909854331165917228) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14698504331) (lf 125351037239380) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 936852086518841364) (lf 16980484325) (lf 16980484325)) (lf 3277145))) (node (node (node (lf 1646725) (lf 12080685108) (lf 1646725) (lf 1646725)) (node (lf 11289668610479358230546) (lf 15435874400) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 48933972369429) (lf 140752723230734) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 103366442352696) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 1080989262411497479) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 9372026952319524274228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16913244378) (lf 1022435875822960708) (lf 16913244378) (lf 16913244378)) (node (lf 1148555360443678910) (lf 1153030368069730352) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 981886983751221386) (lf 1144039658134208540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217785703672605851654) (lf 1026932871938179148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 675618015739559950) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506485) (lf 990910679236673616) (lf 3506485) (lf 3506485))) (node (node (lf 7046897705) (lf 113261777895476) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 1144052852273938516) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 990876590483390486) (lf 17114718439) (lf 17114718439)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 113263388508236) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 1080983764853325914) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057660081) (lf 936831192174034966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624369291) (lf 16912539772) (lf 13624369291) (lf 13624369291)) (node (lf 101716973625493) (lf 837768492375031860) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 15235252384) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 114359947477072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 14362001436) (lf 1237015) (lf 1237015)) (node (lf 138551150198964) (lf 102262635135034) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 17181728988) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 1044956072177893432) (lf 3326217) (lf 3326217))) (node (node (lf 104463940632718) (lf 810742497369554988) (lf 104463940632718) (lf 104463940632718)) (node (lf 7047028805) (lf 9371909873022863589454) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 990906276760911886) (lf 1941731) (lf 1941731)) (lf 3178821))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 13825409102) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 1080990361923141728) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 990893083426488346) (lf 974899) (lf 974899))) (node (node (lf 13892722831) (lf 112156629106695) (lf 13892722831) (lf 13892722831)) (node (lf 16577454265) (lf 8855364995867386429492) (lf 16577454265) (lf 16577454265)) (node (lf 53332287332377) (lf 1044959919126413348) (lf 53332287332377) (lf 53332287332377)) (node (lf 208915598884980) (lf 8560118002699601379364) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3825410071) (lf 112155823800348) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 1135009369001033786) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 140748226920460) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 140751985410136) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414894044227608580) (lf 927836087681400876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5302231115) (lf 1144027563506466894) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 140748226986004) (lf 7584194637) (lf 7584194637)) (lf 3244369))) (node (node (node (lf 598033) (lf 8926265372) (lf 598033) (lf 598033)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360086160) (lf 1022407284762116108) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 1153049058291286042) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 138547525812308) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 9371927873127721943092) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1044959920468590648) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 69826438225983) (lf 1153022671488221232) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1026940568519524380) (lf 1269787) (lf 1269787)) (node (lf 97926681115943860034904068) (lf 112158239785036) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 990899679556829196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 120959433162820) (lf 3227943) (lf 3227943))) (node (node (lf 15503515811) (lf 9371927868729675431980) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 139646433230932) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 140750106034196) (lf 16980484269) (lf 16980484269)) (lf 3391835))) (node (node (node (lf 1384601) (lf 1089620) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 17046683744) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 1022424877485293588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547829) (lf 104466222415934) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 1144039658738401380) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 7896125300132025040954) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 140752723673156) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249059068) (lf 990910677089189936) (lf 17249059068) (lf 17249059068))) (node (node (lf 1279038238836817932) (lf 131949449314332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 118211393151171) (lf 1026932873280389196) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080992019110461608) (lf 103364831592462) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309881) (lf 120960238469200) (lf 3309881) (lf 3309881))) (node (node (lf 15637749927) (lf 12080382004) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629901) (lf 9298140915524447191126) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 103364831658006) (lf 62129454063665) (lf 62129454063665)) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 13690994764) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1035947769116541018) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419117745) (lf 140752253534230) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 42334217805837) (lf 98961684070407) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 8855274923874838855732) (lf 134702859460773) (lf 134702859460773)) (node (lf 972895731106496662) (lf 124809066578008) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496542763149099064) (lf 140751985180760) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1252047976952643590) (lf 15435874332) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1564735) (lf 8855401027962940342330) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 720654015100207116) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 972881985733853246) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 7896044227642150830124) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 981897976518230094) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 120955809284110) (lf 1958115) (lf 1958115)) (lf 3342661))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 14630469716) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 1135039055815114848) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023669) (lf 103364428546074) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 113258623926350) (lf 1140973581) (lf 1140973581)) (node (lf 12819259559) (lf 981883680853753908) (lf 12819259559) (lf 12819259559)) (node (lf 103972048106303450790821912) (lf 1044959919260631078) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304224719069) (lf 1044956070835716132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5973155865) (lf 1026933971449659420) (lf 5973155865) (lf 5973155865)) (node (lf 14161584323) (lf 1144016568390189114) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 990888684440387596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244315) (lf 17181409374) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 94564443127852) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 1080981565829988436) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 990882087907393556) (lf 7315693613) (lf 7315693613)) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 1026915281966759980) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1080961228892078224) (lf 14630518874) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603027) (lf 140752723214348) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 120957420437542) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 1144031961552699399) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 1135006070466150452) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020867820241098) (lf 118759873077336) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093884496544365527102) (lf 936852088397889584) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738707979) (lf 125351037239324) (lf 50031738707979) (lf 50031738707979)) (node (lf 8412634141899923931268) (lf 963882476886474828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 1153040261258608652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 936857580453101638) (lf 3457325) (lf 3457325))) (node (node (lf 3288670247) (lf 1144008871808598060) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 1144039658134208596) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523751535) (lf 990906277163565076) (lf 8523751535) (lf 8523751535)) (lf 3539291))) (node (node (node (lf 1138699) (lf 14630821978) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 12617777246) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 139646433427463) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816351084699) (lf 9371864826031473524794) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 140752723689542) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 140752253747248) (lf 3162371) (lf 3162371))) (node (node (lf 12819112091) (lf 102266124582956) (lf 12819112091) (lf 12819112091)) (node (lf 7896134315035445444742) (lf 1144026463994839116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992018976014504) (lf 87970460450830) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473723) (lf 120960775340120) (lf 3473723) (lf 3473723))) (node (node (lf 12416589993) (lf 112162668904506) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132620) (lf 117655798022230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488242360368) (lf 87970997321750) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3457383))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 12483035194) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1080981566367072342) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363537) (lf 1153018271696814102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403029131) (lf 16107217008) (lf 10403029131) (lf 10403029131)) (node (lf 11363716797751741530148) (lf 139653412798566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151174) (lf 1022424877887946778) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 972885282389688388) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 981879282806915100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 8855364999165921312826) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 124809335472216) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 103366441812024) (lf 3547567) (lf 3547567))) (node (node (lf 12819062935) (lf 119858310889516) (lf 12819062935) (lf 12819062935)) (node (lf 1646665) (lf 1135020364117213262) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387)) (node (lf 3375425) (lf 17181671518) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 13825114190) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656526) (lf 9372026973210245202010) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464106941382832) (lf 140748227035162) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 774698310208405636) (lf 963872583899070522) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002839869819446395028) (lf 8043699249423435006004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 17181728928) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 140753058922600) (lf 2072827) (lf 2072827))) (node (node (lf 14429659287) (lf 98961684070428) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 8412697184591615311930) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 990873291277369356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326223) (lf 107764756758596) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 918828887621337132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1144027563506270286) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1153003977911222292) (lf 1859755) (lf 1859755)) (lf 3342663))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 983124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178595529) (lf 9372026978707803340900) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 990906277566218266) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 117656804573268) (lf 5436219409) (lf 5436219409)) (node (lf 16577257623) (lf 8043744285419708792884) (lf 16577257623) (lf 16577257623)) (node (lf 119311374549144) (lf 1022424879364341808) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104664395965) (lf 8560081975002093977638) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805780629) (lf 8053751836) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 927853681478058060) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 855787292689154060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 120959030509630) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 963864884700430380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698537163) (lf 119854821228628) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 846777894947979284) (lf 16980517101) (lf 16980517101)) (lf 3424599))) (node (node (node (lf 1187973) (lf 1135001672419213319) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 138553095848026) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022435872199081998) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 120958091526192) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 138547391594592) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 8855473082258443518004) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 17181925564) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099734106302) (lf 140750106263600) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698111115) (lf 1035953265466703900) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990211) (lf 981896875395989580) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500738601) (lf 990873291411587086) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 140752253927494) (lf 3391797) (lf 3391797))) (node (node (lf 7046766629) (lf 9371981911925203976236) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 1144046255204073556) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 140752253517844) (lf 16175194343) (lf 16175194343)) (lf 3473761)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 12483231802) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 1144031961552978006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 1153029266813255702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 983047) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 16912449656) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 124805711134758) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023655) (lf 120959567921222) (lf 2023655) (lf 2023655))) (node (node (lf 810731505810817156) (lf 13690830876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100905971885) (lf 963872580610719802) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556818512) (lf 140752723837016) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227913) (lf 990910677626060856) (lf 3227913) (lf 3227913))) (node (node (lf 104464343318678) (lf 138550008840236) (lf 104464343318678) (lf 104464343318678)) (node (lf 7047028807) (lf 8855401038958056620110) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1153029266276384782) (lf 614443) (lf 614443)) (lf 3506497))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 125358150811726) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1035953265466703968) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 990888685379911706) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 102263642062906) (lf 1171471) (lf 1171471)) (node (lf 12416606359) (lf 9371864822732938641460) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769431) (lf 124807187562532) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 8560081973902582349860) (lf 2072701) (lf 2072701))) (node (node (lf 1761431) (lf 981886979388424220) (lf 1761431) (lf 1761431)) (node (lf 21475344440) (lf 1035930175722487866) (lf 21475344440) (lf 21475344440)) (node (lf 128108474179749) (lf 103364831576076) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 140751448539216) (lf 3326229) (lf 3326229))) (node (node (lf 88253503491431971867082756) (lf 9298077842039919706156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 1080977168320561230) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 103364831641620) (lf 1941613) (lf 1941613)) (lf 3490125))) (node (node (node (lf 1630343) (lf 1089564) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 14362083414) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118984) (lf 1135039055815180400) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056419) (lf 120956614590490) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 131950455947348) (lf 14026940559) (lf 14026940559)) (node (lf 1107986675349635222) (lf 981883681256456244) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696389844703002698) (lf 124807187726392) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513900345000124) (lf 846777896827027504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563942553) (lf 1135024762163740700) (lf 14563942553) (lf 14563942553)) (node (lf 97926090784102505085681668) (lf 112156629172300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 140750105968652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 7969930296323065118788) (lf 3309861) (lf 3309861))) (node (node (lf 10847144904496058220550) (lf 981879283209945132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 126450683084884) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 972880883537870868) (lf 15906676941) (lf 15906676941)) (lf 3293529))) (node (node (node (lf 1253521) (lf 12483338298) (lf 1253521) (lf 1253521)) (node (lf 1482931) (lf 16107044960) (lf 1482931) (lf 1482931)) (node (lf 48933972254741) (lf 140754333843470) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 972878685319921720) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 125353252028516) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 1144013269855305780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297944780) (lf 124809335308356) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304359002353) (lf 990906279042613296) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15944730714125) (lf 1080990361923141660) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 1080976068271931468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1153003977508569102) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522869) (lf 972891875030270032) (lf 3522869) (lf 3522869))) (node (node (lf 11342766245) (lf 12080283700) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 981902372954128470) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 738678309885607958) (lf 16040911055) (lf 16040911055)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 13690896460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967751) (lf 1144034160576036954) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419314385) (lf 1153035863883120662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 17046741118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 7896044232040197341236) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 124807724400708) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 140751448309840) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1252013892092182534) (lf 14630469660) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 138551150198956) (lf 1135009369000935482) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 17181925596) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 140752253812792) (lf 3178765) (lf 3178765))) (node (node (lf 10805772432) (lf 9371756731943835041836) (lf 10805772432) (lf 10805772432)) (node (lf 5973352521) (lf 981897974907617358) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1153035863346249742) (lf 2056429) (lf 2056429)) (lf 3195205))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 138552290541646) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 126451891093600) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1153022670011826202) (lf 811059) (lf 811059))) (node (node (lf 13892706443) (lf 1135019265209892940) (lf 13892706443) (lf 13892706443)) (node (lf 12416508055) (lf 927840487338524724) (lf 12416508055) (lf 12416508055)) (node (lf 66526426865737) (lf 140752723410980) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915598884972) (lf 103365099634724) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5972893719) (lf 112156629106716) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1144016568389992506) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 6493992581253686394892) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 14765490270) (lf 3277079) (lf 3277079))) (node (node (lf 125905424130211) (lf 8855364991469339918380) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107537483) (lf 9372081009808703979598) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 6493992585651732906004) (lf 7584194605) (lf 7584194605)) (lf 3260753))) (node (node (node (lf 335897) (lf 9060483100) (lf 335897) (lf 335897)) (node (lf 132503030833297) (lf 14362280022) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823225868432) (lf 124807187365900) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 120957286219812) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 117656804655190) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 1026919677798645812) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825607806998102042) (lf 140752723574840) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 855787295105073200) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 32437539397643) (lf 1035947767908483100) (lf 32437539397643) (lf 32437539397643)) (node (lf 125907571876035) (lf 1135019264605585484) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 990906276626694156) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 140752253911108) (lf 3260711) (lf 3260711))) (node (node (lf 1035920284480454790) (lf 1026915279752134700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 1035953265466703956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 990896381558767636) (lf 15906480301) (lf 15906480301)) (lf 3440987))) (node (node (node (lf 1646745) (lf 1106004) (lf 1646745) (lf 1646745)) (node (lf 1532083) (lf 126459138850916) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 124809334915092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 138554908639412) (lf 114361827065936) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161240211) (lf 1144040757645852677) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 918836585008037946) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 1022435875957178438) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304291885296) (lf 1153040263674527792) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 156132597465100) (lf 1144046255204073500) (lf 156132597465100) (lf 156132597465100)) (node (lf 127007486173379) (lf 9298194953222417596492) (lf 127007486173379) (lf 127007486173379)) (node (lf 8855486620552901755048) (lf 936836692953399310) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 140752254009424) (lf 3359035) (lf 3359035))) (node (node (lf 11879653541) (lf 126455917625396) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 9371927891819419615318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 882793497961725974) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 131955086458956) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 9298194960918998990938) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 140747555454998) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 80999653353768227677749252) (lf 1026919680013271092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702322458773) (lf 9371783757939645825076) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 15235514528) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 14765260894) (lf 1024123) (lf 1024123))) (node (node (lf 10268893331) (lf 16107044892) (lf 10268893331) (lf 10268893331)) (node (lf 8523341883) (lf 963872582892437562) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 990869992742436876) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 120959031279678) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 8043618180232095678508) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 9371927887421373104206) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 140752253468686) (lf 2056431) (lf 2056431)) (lf 3162439))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 786516) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461298487312) (lf 1144046255204073568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056437) (lf 140750106083354) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 113258758144078) (lf 3288473615) (lf 3288473615)) (node (lf 12819259543) (lf 98962489638964) (lf 12819259543) (lf 12819259543)) (node (lf 103972048137830297584074776) (lf 140752723427366) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224719037) (lf 140752253648932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893333) (lf 1080977167783411740) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 9372080998813587701818) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1153018271025725452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277083) (lf 140753059151976) (lf 3277083) (lf 3277083))) (node (node (lf 125906229469349) (lf 1080958476085788716) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980291) (lf 117655797940308) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 1153011674492731412) (lf 8389501005) (lf 8389501005)) (lf 3473749))) (node (node (node (lf 1187975) (lf 1035922481221517356) (lf 1187975) (lf 1187975)) (node (lf 131953275011216) (lf 125358956118106) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107619411) (lf 124805308334094) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 140748629737510) (lf 8121131109) (lf 8121131109))) (node (node (lf 1543675923) (lf 1144031962157006934) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 1144013269855109172) (lf 8120639513) (lf 8120639513)) (node (lf 1126020867820241050) (lf 124809066807384) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 115457101795695841518534718) (lf 972880885416919088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10404368996933625331722) (lf 126450683084828) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1026930679425286276) (lf 8855401037858544992332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 120955675066380) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506477) (lf 1153035867104346182) (lf 3506477) (lf 3506477))) (node (node (lf 3825541159) (lf 8855464070661142249516) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 1080990361923141716) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1153035863748902932) (lf 7584211023) (lf 7584211023)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 1089632) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1022425977131155478) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 127555966599272) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 1144052852877934716) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150620029098) (lf 927843783457488954) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 1022435876628267088) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 140749300285488) (lf 3195139) (lf 3195139))) (node (node (lf 10805764239) (lf 112161729380396) (lf 10805764239) (lf 10805764239)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 140748226936846) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 140752254074968) (lf 3506491) (lf 3506491))) (node (node (lf 15637815465) (lf 113262180548666) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 1135024762163822678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 140748227002390) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p31055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1723dac7b500b9434602e90d1035d43a63f888231069439e3e5873190561cc286fc14d21bd205641988150c752fde24188ba8e5720b43954ba781be04625cacba709ea13dc27c8b94974f2fdc5d3850118012fde281850517192e5e5cb850717dd2e7e5fb84fb173d2e2e27e84ff171543961c0842aa1c7012c02682d2902f208c40b863a8ecf20cc3b3471f90561c7a3d9c7b30e3320b438c50e1825e0b3a86fc0d700f54376025804d059d436e06c807aa1b31c644168732a1af0d1c23850d58f7211d2869c05d036243463a4870c8e23017438887cc8f6b1c3c40d87b48e97206c3a550cf91e623d403d50cd819e01ea865c15100f51f6e341850308be13443ed87eb0efe211c17785890dbd432611c8316a18f081c17750c5826a04f42444fe39f36199c7f150c388c20d041be50c18d5617c41e386ed0c961372858c6ab09c2137c2d090b0a17f083401650bd8b821ada85dc7810f261f7285cc6a90d0e17b437350b78a1e3f4e7e987d28417081c10581ae8dbb1a8c27c86dca11f423c37347c790461f1a85ac7930f011ff640787fc8dbb0c7c36e483d907a1ddc36cc6a10db218d417550b39fae20ba858c64b0dd942be2cb859306523e32856c45f09ea133a3d5c7ab215720cc3f150a98d02178436b50a78b4a194c271504586d214fa3f4c7e920893f462e1809d1fa142962ba90a383fa0b9a850c09d069a0f6284fc443084942761de83f6a1370ea403d50998b8e1be284bc71100b93e4635685ab042608547c8509583f615ea3bac7df0ee9424e2a68578a123172430f47098e121b5a847c64d05fd200e2ee86d68b23200c2c8508d8bd21b92845c5cb078e41aa844c6890dc9421e34f86830db54146356865704fa09fc82884e48e071c0c4185027886217ea3eac277205d1c26351883d10821c24381882f0faa409c2c086b6a10b20fc3e950458d46134c26885872089420e3618ea4a1031a8436e416b8d5a08540b583049fcb179436e47e98d3e20f442087090e0620bc3ea8fe48e0b1c143f4507f842a0594820c323208141f62548488a0f71ab413b8323060113162d190768983130403b84c4a0f304bc0c7425f83fe096212dc25f00e2096a83bc6ad064a3e3283ac6ad064a1bb2839c6ad02d23e82838c691025e0b4a837c5cb063541b634882d2894704bc24ec4a30c961272835c5eb0b5941a61e483c500591ac635086b1205a419e35086810bc21b622a1c5150a85419628c85ef06f61a342aa5063877a3fe2830c5bf0d77199c35d505f8dde1b9a82ec1f503de14d282dc5190a3a075a400c7091002164282cc7050fb5415e28286a120ae1ac441787090fa620f43c850578a0a0ee42f286a10c5618b436b8453099d415641987d4a0a70f34828c3cb0059413e10790298d5a09dc814504d87860efc016445388a61f521a1c095068603dc016504b849e17e2824c5590a81411e3fd8842a08b18cc36b50438a36147401650418d5a09dc183503f8d06141c36b47ad901e1eb281ec5b708620ed404e83d6a07720c44198808a0733e5c4034ff98bae3fe281bc5dd206b1a8436c50338a2e19c42e68534a063145c2e88ff8a05f1a4409782cca05b406c41e502b8cae12923fdc8230ff540a619182fea04f1a8c267862d0d69408e2ce8593204540962308691025e129236bc6a10dad408e3388534a0431f4c41f87a8a03f0544173501d8fa6406e41f882ea033039c0874711900a1c4280bc27b0cb203cc166501586720dfa809c04d0a8e075a155c03d03de06740e342a185421914155501181ae065a053c0390472029a807c46109bd403607680eb0cb1014602980510102027a805c27105fd402613782cca00f00ec0a4807a8a9f14642a785aca00b06740e25003809e0cfc1de837ca003013410681d69fff0bec7fec1a3042d3fee1ce839f07ed3fe6356820f0b593fde2f783bd0b593fd602681f300f5042e074810a9fe70f042d64ff18c2e115a7f7c04f074601ea7f6cea70bea3a5a7f5cfe70152175c1214fe9875a185c2bd4fe78072029a3a4c82d0e9100060058003000201741b5870b0f3f20ac3cf46b98e1220bc35c4fe589a2134c3168fe38b021ae27f0c6a70b9a19c43664fdf81ce04427dcc6ab1f713f7603784c29fb7116c25484869fb3058c0b3802c9f4711843558fa309ca0f2c1bf4fd7907e1dda7eacfbf0a153f4e41f87e088a71c0c420444f889e01cc2294fd1885e0ed41eb4f8f9f1e13927e7c37500593f36217850e9f5b170c7d64fab83820912336c5130cda16f47d54fcb825e127a7e4c271055114ce28b85329f8f1cd440d87229f8b1a4432c4fc38d560f0427147918d4217941dc86d70c66133a383c7070f213f0613b86589f7f3e5c3f04fbd86b200b27ddc6ab08c23ee61e384dc9f6f1aac7d14fb58cd217043594faf8d5a09dc17f47798d423ebc384882f1f521de438188410db61b74315857f0d653ea6176862f1f513ece4208fb190661de27d7c6a10eee20f417686350db53eb604e82249f5706b42934fa985de160c3594fa7875215ea7d2c6a10fa61f543848703105e2104358857f0dad3e8e1e38fa188c213927cfc4af0cfe3e7633182db0d353e6e351845d099d3e663c38f97907e20f27cac09d1a5d3e4e04e81729f23138c7c7c46708d200b27c6c68b0dd915d6037807504c515ce2b980790ae9) (ReplayFast.packedGroup 6 0x45c67cb84cf0f7f161c36b47b98cd6116c23887bf0f7243b43db8523090e45be2ab83650aa145b682c84d0a2d7155c8b4c4a70d2d459e81686b2a2cb06840e151638f8220e28b0c33906f942ce35990b305d9417e32f845f0956417a8afc5550aa207d42be515d88de37a28add059108e42a202ec34f0f0a01728acc82322af1a5c3e2c7c51039455640a8840a277173489d505f869a417a8a9c703103d45460a884caa29f197c2ad8698a29b08042bd514b8fa21f5a8a4c45f09563e6c24387c70fad451e2ad8feb8b763faa82fd05f1f4545160e082a2a2871704359483fa0aa1c0c41f5141869a12a422d866b08e144fe08c913d8e621c0289dc6710a6544e61db87f6a26f3f4c28651358a4644ce23891318f821fd2897c4eb0d9544b62df86b2a20f174c27386caa1d7407435a50e58ba61b3286fc4af1f01431e259850aa17b0edc26750ad83fe15da847c3b9099d417e23887bd0fad411633084b30d2d406e23084dc9fd70d342914fe383fe15ea211c5a108453f2e19c83809f5312ac34b4fa3876e3e6a6dcc2811b713e3e28b9106974f006487247db8d4a1f6a41fc69f1fc520ce3558f8e905b00e47f5482b8d3e3ea2411c68520892086354908e9037013c7d147918a0a1e42209c515082520663488fca9027010c5d3480f8a2a43aa406c1fd21bd2016350901a841700d410547ff8d4a431a3fbc6a321591fc634f90bc8fdf1aa482f42ef8d4a0bba291c5130a45041601981048a7f145429f41b1806a06c20d9c035036506be01a81ae86a300dc1a8434f806e0d3a1a9c03706a5028e01880a2813f00c404f40a18062028208cc04302310476021811c8237010c08d41178086045a084c033021102c602080b08167010405941cf808a073a0e6c04503990d5601b8354836b00d40da41078066041a1b6c04706d90dbe023836e86d7011c1b546db8d421b6a2a0c5150a811eee41987ba8fd720cc3f74713907e1c4a3e2c83f0fed1ede41f87c480232014008479b900a1e6a3abc8050ead1d36402874c8e3b201438e4725900a1c923d2c8050f6d1e8e40287a48f33206c3cc475590361d5239ac81b0e691e4e40d87a28edf1e4c3b747458f261d123e4c7eb0f911f063f587c08f5f1fac3d747438fd61d0a2c8c80f0b211f7e407880c8fa3208c410476990461da23dec8230f791e7641187f08f0b1e143ce47a78f0a1f423cbc7850f4d1e0e3ef87fe8ec71f7c3c147618fbe1d823acc7df0eb11d3e3ef874e84db20b413646ff905a1bfa3a8c82d0f2d1bf641586fc8e2b20ac3a8463b903218ea389c8130c7509b63b1826c80bb1c5402e470d8e260172385c70d00b91c06385805c80231c0400846ff8dfe00423c0c7810f2644ae42486dea093176c28a90489fcb1a847f242eb8d4a0baa179c6a505e50bb635282ec85e31a9417846b78d3e1ada36fc6a10dbd134e35184d289af1a8c26b44cf8d46133a268c6a309a1135635184d48a4b144c29245278a26149a19fc04f067d2ffe2e58bfea1df1464877510b8886442a884c5c92211430e02790c2a11b1aa484650898d524222894c1f12025029e06980a6a0bb145c82e50198076406280ac04f202940fe2f2903e9f431aac7d0500f8d56403a805c6ad201540160f790049fff024c7ff410b8076042a7f4c2011fd1075e02681d68703013c1c04385809e0e121bfc04f06fd0df6027837c8707013c1c146e98d521ba2373c6a90dcd1bae35486ea8dcb1aa437246ed8d521bb27c6c6a91f19071601e81c489c31aac27044df8d56137a183c6ad060d139635584e489bb1aac26e44e38d56138a367c6a70d9d02ae01c80aa815300e405441a78a3a069a1a2c51b0689044601d8110821b00ec08640b9809202e22aac5190aa93f7e01d8fde815b00e4056410f8076043a089c03b022514d628b85348aa714642a945518a3215420e1c03d0385071e01e81c6839300f40e4435d807e0d721adc03f06b50d8601f836086bf00fc1af4363807e0d8a17fc6ad05fd0c06356830086071ab418143058d5a0c127dac69f1f6914de28b85368a73145c29c46d18d4e1b42366c6a70d991b2e35386caa14f1aac853505b809a416a37ec6fd0021449e04885aca24b0174082872b0e19448e545824f131d44861c0851b0682196288fc65901f2446288ec5a7042a084c32c911b88c6119401651198b4e169404b9042882717842a0433f88260cfc1bf51178b7a06b4110511584ee0c8c8385113809e1272883c51d0b4e071c1224bff84ae441a5d2cba509fe13f45c94ba5974a141c5ff51118bc22a12872c02507924392887c3c9016e025a886c14f032d442e2f58e45877a109a6edc34d1aab376c722816f1aa944262f584430c49441e2f584490c491ae634f86b8a1573e5c3f64831a15620c241ec69f1079441633285b90d671a7c359475d901e1d72881ceb91baa0a14784510187723e6a87fc36919f543f62f586209f333e6419746b58d3e1ad287dc2290b5943e66da8d3502de389a80dc45f0a06134241ec6b3203620f23d8c80f0f6134be18f886e8fe7140c36b47779a5e05bc71146b98d721dda143c267050d1dae14387f3101e1daa87bc317055143d62d18624a1e70c5412450f183b632f26dcc03b007a040c18d8db8a1df179c2a947d38fa620fc3f0850aa1db203c3f950eb8bc214fa387c81b0e1e)) (q (ReplayFast.packedGroup 6 0x4c6e81a858905d511b63b487d1102e0a24236869aa6331a6498bc7d110154c561278220850f0b6c143531381ee11aa988c31d1f5d412e2db904aa37f46fc48d530f8ada179c30f530d8d164232844c5e921114c2e34a8470a61343b43ec530787520d8a982c5dd063e4982981d08f2603416441c86b6a5ff1aa4345927e90231ebc40852fd86521bb297dc20705d54bde97b8920a5f3081c48052f78cc2244a97ac68f0cb14bae41292eb122a19fc25786970aba2474979c5ed25df0ca47c652eb8d124bac97886990aba4bba978c6890cfa4bbe48e92ed86521d82975c2d505b6242c96ac32925a94ba62598912a5b74b6c42252e784e23f24151814902191fae3f58808a5cb158c970c52525c21a62971c5630a454b863f5881ea5bf093412552dd8496091c0dc821100594b6e3ef85f8a5b316cc35b4fbf9f7e1b5a81cd0390dad4b5e2e891bea5ab09bc81751d38d5a474a969c32b1e954b460138021024248d2967d00d257d4b361c0837d2006483a965c0f301e21962393c7970e4d1e4e06080a10e361e4c203836aa5934af438052c788de4b1606f81088803164c2d083fa87f310042cc83f8a5870fd41f285aca58309f410983048f0b0e2419b81070f0a0d3a95fc14702194af63988116a57700c40628700a137152424883808633009c011816d09ce0c62307c14d0196426a301c60f0c0616b20d5c1ab06a54ae633a8538a56f1e5c39d442988de0cdc1a74423884610a23b0c5ed0dd9094e386876104a54ad61f68456a40301d490052b3822e00340e652b1829a065a94bc68b252d4abe34586e8a55b0e8c1c14e458be23912955c14f25464aa60398196a54f164c2d083fca54b4a9425984af13754a964e084a9139138662428e188f0b1e1439752a3829e1322869c787065d3e2e2fa8f8a8abf00d42af855921a54a8638a81cca53f01e40388454a53b09840fb8248a537039c086529981ae098403a8196a52f0ca4374529581a24432949c38f0e1d4a4606d845500f20982947c5b323854a36348812f205641c2945c5990b56090a1f7c5d50ce61b42168c3df07de16b2164c2d10c9a0b22944c13b01be4a1e2418118a50b106405c528381ea1962940c0df020d49fe1378658834306840e3527d83f6009c806829f24f714b40e3527988320e0a93bc0e902190abe15d82af0cb149d6297835ea4e71a4424f5271810e02a2937c731102549b60e787150e8d1c8603f80b301421c64390526b820a484408c526984f600b221fc43f0e451cf6071815f02321cd439e52678a560d7a36ccf971fae1b62932c7890f0e3ec47cb86d8a4c7195432482cea4c31a9492f85910efa211436c525f8c6218dc92ed0351f673ecc175525b878e13927e7d11b246a126c0958fcea4b307dc0e35257a0d2483a92ac1f90389426e01f909aa4a714bc1b1525188c2127a927c4710f76207a926c67f095e13d4243524b8afe40d2924c7131039491e31a82eaa4771a9c91d5245856a0ac4877524382920a441735241810602ca21fc735022d10e621c8055087d48fe0cc81cea47b1c342b5c7830ad548ee35486f4a47301c403782e6a46f48dc577866f17d548de3308663158948d688d849ea4671a048339047101d48c6326922f8cae127a7e5c39d1f9548b63e88842a45706640d75229846a0712913c0cd04b1489601f803907f5488e84092219f7e143a90fc6ad04ee3f1290ec14b0225486e3228304a43340b435b52178952040c90ac45b08e9484e06880aca4231cac399520f8bde16b27d6c1a91f594836081828896bf10bc5af520ba40e1b0c90252098cba1ad2903c277064a47bc373520584ee0c9418045278b76149a901c26705d94806037826087b30edc1ec51ff820611e28fdd09723f51d068428740a3fb19ec36d51fb8f9a12f28fcc7e50a1947de8fb8bbd0966301a8fbc4af09522f928fad11d05fd47ce2ea830d0d991ece3d980a2a3e318cc2c384ce8dcf1a2c19286e6a3df168c18351ed8baa1b328f5c5ef23d31a341bd855092ef040c4bb51e788ba19ec3df51e58c6a1b7a8f1c6670d6946b633986cc904346b441086cca3c30b5416651df84f2075a8eec5830d65476e33a8658a3b311742684527869a149a8ebc1c105514756555842f1569474e138911d201547460fb8260a39f41a42d651458cea45128e6c6b3205a1b6a8e5d11d060947263468658a30317bc8c051c78cea14ca2c5c58b099d4716042802c8fb705643ed51c38cd21aca8e0cfa50fd146fe0e08534a37b09c418051bb842a0c0a8dcc1c10a7146de33486b4a36b1c3c39151b380f201d4265507d88b641f28d8c5ab048d46be06883fa9043164c2cd8820a35b18f432286e70b460bfa8d5c705104d46a60378456a34f09c41525087a05a421a11fc23f0b5946960e085d10a71468e03784caa3431604359519f86161b428cec4a705aa1a6a8cdc45b08e1466634184a90db6465e7df850ca32b083c17f519384e219628c8c66709521ad4418850c8f6b1ed421e518fa0b2211c36d518d8cf619748bc518b841e402a8c4c0891fcd461e22e87bea30b20e48c1c74302e546061bd8420a2ff199c34184a922e745cc286517d867a0d6a8bdc6870bda1b928bccfa5099e16042c391778d6640b436b47bf8cce20fc7d284cf10821efa8bac4af0a1945ce3f187e10e063e5c359857f0dad) (ReplayFast.packedGroup 6 0x2482997c6b3203a423a988c9190a7e11648188925122645242f889110866423c863cfd3218d452629f864b266914fe81889250a7e4ce233cd1432076412a29fd311124214fc48a8679122e40c44929331265e19fc28083692292244a998d0310d162492988d031124a1a2c98853278d66454c34b5311a062249433c891707724cba29fd031124a1a2497b892126624c4448e85db0aba09dc19286ed0dd2168c2ce82ff243e1afc49185b30d6620dc41a87fd0fa214fc34b8365094e126a988d031124a1a249884679a0622494993867912424cc633e9330a64f4c9c4905335a06241d44925327a64e246499a8915095e40c449292f722b24ce648e8687262145662ef85150aba456299bc5f11f194cd613b9031124a1a24356816909be13942d585a10b4a0f0418286e50cb21afc2795333906e1f7c2fb5331a6222472997c911265b17c483a505189ca0f348285031a06224628b3d16720694cae1bd868d09351fce34187f2a64f4b844885325a0e605a42d58306a647158c34b5031a06219ec49050319242177490786d710821c0c96c892310921c1c42187d10da617cc37c9031061a0c2c480890b049e0b6c19950319fc2246c2b1867b12324bdc818520f89fa483c48a46c588c2146490f868d0d8a2494988c3250ec11b1648c8921122612cc339890b0ce21a3497b867b05b61a6c40e8f970db6200c7f1891f061a1b1c35f86c5263945760b48300a17b1a3442788530d5a116432b90bd223a243c2e9915ca41f13e427f8917122211849704ff78a323fda8aec519211e133c48883b3241d3d667ac915d1f013f063568fc0a5e342d44249034a5d70f047d052e182d2496a96fc3c708414a2e37786cca3d31a2c84ec5e906521fba3d4c5bd05b606b497043e183ee09621b9d2f70d350a0e48c92f70506247c37789250cf642741f088430fa20dcc1f787a886e72464141891f0dde249433d909d07c2210c3e892f70d7a0dcc818d2e90d2d0f8681a90670db617642f2891d09fa244448a90310c2e47a21b9c925213a19ec48f891925ee155c1f083730afe16ec81a891b108614d43e881c10f53242c16d92e90d350f8648c890f09ce244c48b84b309f2465c8fe4373a13a19ec48c87a9085a10bc48885eb2062210c42387d10e0a4a2c1b9917512290dce1e784eb0aae0f1c8c08421123a0dd41b9855b06b60f82945c42d0cf64bdc27e84f90a12245448b869b1f6e0f1c16a82db084e242c0c28189237309bc34882cca063419c36d891d09fa13e448a8917078e46023d4c5570cf624643d485870bb217842f2891d122240c436d84fd23d2245284ec31f121a083c98850318aae21143d6903107a91ea62ab87a920630d1c299891b069a244a3d4c7a9079e19ec48c92f707aa163c1da891309d624442598fe3206a210c42087bd1f6211c422c863924b60bac0b4890c9fc70c7c2fe890c8f5319ec48c87a91f2e40d436b831f09f2243448b85fd82d241ea1f0c53312350a0e2f9891925ee1be484e86bd0506242c1f085fd0352070448d85b10a4a43b497545fd8506242c1f0909d12321a9c97b85fd123616c47f1842d086610dc488890f077a139c48989170966117481883fb068e44d2818c3bd07c24bdc4278853014a40c41b291b9123a19f42ed924f8d2e1f1429f51b98be2146434383770b5a46fc85f50318be210827f1c5fd123616c4141890b07c24274353884f10a64bc43ef85f70bfe161c2ec85db0bbe093496f891d12224a2c121824b121e1464343820d04220fb48df802d06ee10822fec28312160f8484e91b91fc64bc481887df0afe16d42fe890f049a0fc41254fe38a6a46e41d485170be62464353884f10a610cc21b8911121e17c41de835907e216b4125820d04223f8c0168687237f09d480682a8a0630a0c48583e1213a4c8c97843e18aae158c8df4283a13a0a0c48d924f0aae15742998535123a06a42f686870aa20e7419c835b068e246497b84e707c2244c48b90310966117448684710f861dbc143524f8506246c16d909d12324bdc993924f0b0216d448784e71226245c259845d0d3a207c82a87bb099e11c427b8347122214e42f881a926494c9e48c92f7104a4ba434e524f8506246c16d909d25ee1eb43ef924f03524c9c2fb85ff0b12161c2ec85db0bbe093448e89110d0e4c9448783d70132091c107890d04ce0a1c3b28fd705d64ca618e86eca64b0b6c48c92f726494c9e16d891925ee10cc21b8911121e17c4992c3bd2062244c48684b30d3a0a1c3b3881ea49f246497b8539068e4c8c21b890f09ce244c48b84b308ba493c34e5323868e1f7c3d685f70bfe161c12683d504960fc44874283a13a246497b85630b620a0c487843725e243b43ef85250bee06a42c392dea5e3246497b92eaa5bf1eb43ef83d70bfe026496f42838a260b6c48c92f709ce244c48b84b30d46117434e8825103e207487687bb0a4a11d414187130cfe4bc448a509d92324bdc36883ef0ce2244c485891b09660b6c2b185b10d3a209441390ed0fbe1c142918525068e0d340d4890f264609342fc85ff0bbe10b484e8910a6471b44338891b12260d34487834712324a2c990c3f7263f10b4288531d923624040d685bd25ee213c98e882521da14942ab855b123a3afc80290eea63b4bdc34c914f0aae247487785e703a6188430f80db04b1))) (q (q (ReplayFast.packedGroup 6 0x25c412193910c82195428b851d054a071c0388075032e32529c9c3ed01514e462ea85a712e24e2c64a4cab83ce0784655538f87320e5467550d1833243429c6c14924ed4e2e0a6819701ae0344123538987e20d829c3c08501714e1603c807304c14e0e0668260a70317d412952fd8c92167497e537f993a328c2848c9aa5fb4bf437c537d82a20e84265537b8e6e04624b3c9671a354de603b937892cf145c28c8966a6f301e4173537782fa05e41665375828e044a5a9c2ed02e21d0c3bf4b5197b615645f0496b96aa2d4c2ad8b5092d3046487384ba92cf25ac4b4855d0ac6259a575c55915d54dce05e9096a6e303a408850198a3a0aac0e380752032498a9b7c4050f694db61d28852986b145c28c82010af201dc1734c318a2e147467d4c2f986230bc2b18c349863156c2ae8c30a6d73f5c3b25369804202a29b3c2ab24c54d963cd8736a6c71b0c65341438286343e3248653093d334e683869519a525be68d8d0f0d2a335a4b4c5170a3225bc2ad8968a6c302d4213535f8d86327a9aec2f10b1e13529adc5170a3a07ec0e351358b760d3489a535999ea11bc687535789ea117c26848538a2e146c1af47838f061c32427c84f10a601ea9aac197194d424e1f383a506b925c62ea830f21261b0c4b88ca6a1bb07d41655093861e17544b88c9e9b47192432a90dc9b1f00ec6d14971a12625c46c78975832e01d40a088e58c92195428c851d11c925c60338069032d25ae28b851912d625d42ac8970a6a705240895351874a03541f58456a69f21047d882eca69b145c28d83a706bd424e849814d00ce065a95ac0d525694b5e0a8807b03fa07e412250ff81aa11426c0c6490caa146428e807502a223960eb82ce91af059c0b19042917f19242ce85a50ca614640258049009e2394252842b11ae360445f4cfb83f2071a5cbc6d3172a2e5a641ccfb1a12120c64150939b1e4ac27c7c1f103ad368e07480872085366e28b851900ee01d42bb4d8f80e2035c0688f8e9b1301c40cb4d838772134a6c0c50721fd35be33886d09ad3177433d9034914b19d496b489d8746424a14fc043053e35ba388c71109751f361c6833708de0dbc25e87a30f990b062e88532853f01146c180471b260b0415b8d89113a19d46c68d9b114a0e8c1ce8da3053e363a452c675008a360c0238d93202e363c8498da3053f1a5447888d11b0211bc14f8d68913b011c6c9889d1b1a366a44ecfdf1ad201146c182b71b120b040238d93113a11bc6c7839d114922760228d83113a0a146c082ab0a5a368c34a88d0914b3f7c6b482c1008e364c19c90170a5622946d1509383ea424a478c6950a4223c280bc33906bd229616080451b060adc6c4869511a2229423782851b1e3604298835e8583011c6c982c11b1b0514637c49318db0e842634341878e109a160cd7f1b3601146c180471b26012c6378c6d05860b1c16082b71b1a405c32c934b1b120d04235832b1b0e07c406b934d22420e141cf83c7084e17ac130534d808a360c0238d930a9a368c34a888ea697125c24c8658a69306740e1534581a63f9a926c45f24994d0e13e821305fd043e0a3810ea68314e40fd8532a63b10dc2198a148217052c08552e38cbe4b8a75bcd4d1d6e087477152e981a6036c1fd51af81b246ba969c5c9089a03441fe520f896619ec7dfcfbf0a19185630a860b0b594146025804903293f8e0b486290f6d0a0e14189208f6f05a41b983068c53195c82843738b56084c10a883285074ba44928919241e0dcc48a84af04ee0c8c14182db12161edc37a830b060205a448b86290b0e4d0c3f947b79f024b4c77f8ea50a7f035c8864283a5ee4ba44928373122a1a0c48c920f095e09dc34d881f103a1c0c7cb86d70afe14fc359892305061ea62608f808a7f0dcc48a92e9124a1a0c40e8f970dae161c36d881f20aa3f8c180891702aa117c26b42838506240497b92e9124a0dcc48a86831f2e42a448e868f0a321b5c2ec87b70a7e247c18586bf12163f0422c848706ca15442ab856d0f52246a141c53f123e171c1868282a5d314fc48f90bd8bd241da844c20120eb0534173437386e624623dfc45d0a0a1efa1b9c91306e6248c8f19075124a483c97b8835105e1f447cb90a9123a248433d84b30dae1a5c2f2855723d6244283ac53f123e17a4362c68920e90dce29f891f06e624942b7c6ef21110dce490853f123e171c33d9345121615bc18682db06e618f433886bf0d8e4c721b9d34512160b6c33d8919241e0dcc48e934121510dce9a2890b05b619ec48c920f0a321b1448b921f217a244c3eb84b30fa20dca2b7d345121619ec48c920f0a7e247c2e392f725d242a436b891d0bca24448f585570ada15bc48d93490d9a0a0c3d48900a6930dec3468643265612949a3c14509954ba642187d1268a242c33d891905b64ba29a2c919241e0c2c339891309664d0c4278853215247f448e831d0d1a474a9a1d19712314d0642187d125d34ba41b9533f86463c7239fc7250e7d4cf62e3933b861646b299cc81d0d354cd6341845f22f14c468f189128c53117c26790850fc245d2313c6290b26189a411c5151045452637786e6a06317a4373453fa0622494192853f2292245c32586572062249437685a302d20c1a8a4d149262240c449285f1122213dc48c5331841e0c948055311a622) (ReplayFast.packedGroup 6 0x3b140ec8cc3198a014c076927d0c7a0a62029c0511d9e077c76281d9004e014c0eb411fa23649ca02bc46f066e4a249b2835280a700a40288ecf03ca3ab40f68ee524ea3b646e081df1d8a047c70280570a76153476d836f1dbe014c24182dd0f990dbe01480511d9e079475681ed1dca49d476c81df1d8a153476d83370a76130408f8e0500b6015c06e847d06de1e5c39d81188e5f053c3d94299804e075c13d92f4835714bc2bc4053866e016c02b8053258e11bc28f872d0f360d4a029c48300b6015c963846f0e521cb4397879f0f361e9c0d584ba80a3008400d8015004e00a46618cc500a23ab40ed81e71d8a3b9415c80530a9a14c488d889d23b60a6415dc15127e10a666628cc300a23ab40ed8ec5057209ec0108027002a006c01481e71dca014c2a685312236196444e852b1db219c428f80dd023e381402b847d05760462029cedb00a23ab40ed8ec50572079c772827b023e381402d805703b20374010801b002a009c0148cc3198a014c0a883af282611f488d81190cb21cdc93387a31db20cdc1b7853b0af2476c9f840539db6014c76f41ab80b6076419b836b06de0d3c29d842f0af20eb476e405381ba047c70280570906046439987510e561c640288ead03b63b1415c81e71dca09ec14c80531db20cdc9d3805b00ae4b1c23781aa80a7014c0148cc3198a0ea41af835b0a560f3c80686591b8203dc7168ee107e234ec8dfc16f27f50a660288ead03b63b1415c81e71dca047c70280570052330c6628281237e19d414c8dc1258e3b64a0ac3a906bd014608f8e0500ae037401480510d1e0ae43488ec503c23b94a098edf0a623b6c24181190e661cac3a8941505020a546e092c7283349d476c541580b6076401381c70a3e14bc76c833706a611bc9d3d3531b8114c61d183808577505476f4051998a330c13d82bb00a219640ec828b023e381402b80dd203e3b7c08b802703b2071c2988ed90a3e4e9ca0acee10e661d4402d93a91b8211bc1aa83cf09e5014632180ed08ca03dc6e08e2d00a2130476f42c183860b040e3405180ae047c70280dd022e1ccc395802100a20a0496381051db23984a0b8ee080a3015c08f8e0501ba045c399871903b2008401381c3038e08642e885331dc23984a0b80512829505e0b794159a760344a08c3f101510aeea0882baa8270544a0954119986331493e8dc100520a0414582e508ca49d476c94111dbe504e1d784c6a823047c702805701ba5036963843da57a1ca215dc2bb058f053473042bb83b20b9a08fc1d91986331408f8ecf056e0aec76281e103b63b9493d8eac823f047c6618cc503be07940f68ec51d5a3b94163843ca817006c00a83a521b550261e793bd81a202a221ed3bd2595047e0ec80e728120a8401380f1054a19d40e282190052503477292751db23b3c1408dc1023e39840ef8ec5113a3b6c0ec940b0036005403d857d0f66032c06c85f31a76361476e840708795026a068ee5281207646618cc5056e1a3c762927b03b63ab2a07c0d11fcd5026a048ee5281b07840f68ec5056e3b3aa04c28101ce370402d805703b203740108cc3198a50349658675281215e2a06c0e701e218f415d82a4a817016c02b80dd0042502603983a3075a0ebc1d48edb1dba3b7c76c846f02121cb43cd8429079e0f4ca03c0a91a7549ee079802725960a2c93d540588de500e1ad8ed8a3b709bc8ed540186720e741ad53ff87d611429fec0c507a602829fdc08101414fe634493c6a7ef080403d42c580fe02f405942bf857e0b1432c53f5810a032405453f3890a0daa156c2b5055a19629f8c20105cd4fbe043882ca7db03a49dc5293808e4a4a9f5c015003601ea9f4c013003201ea9f3d00d02190a2e14b828b0cb14f96037807309954f8e91c910ca7c30cec1ae53df87e20d6a02ec047066e01727f8c3ad1fe14f761008578a7b717bc2a953d98112022c2d653d78a5e0d729eac40b016549d61d49274a69307bc9a453d3880e02ca9cfc033273d4f46019813b072e4e7a9e7c3370a7a0db29e6c07f07a6028a9e5c0c91fcd1ece01c80d100f510f61c880c107a601fc3d9843c882b105420d85aca7930eac22b53c78be21bb29e2c65d0d651b6618f82070db10fbe18783ee883f0cf41b0441d883a107c2d653c3870e01cc3ca8429079e02a29e0c0e1050a04129dfc21d01454ef629682aaa7771b0c37a53b9829604327eec0731fb94ede0ed819903654ed610081f90a694ece2e483fea763023c05c53af804602e29d6c0370726425a9d5c08301614ea614c9352a74f19cc33881c6a74b090c12480d301514e8e2d385170a3a4e2c054807101a6071c121538f811a410a9c5c5a7271d333e27586d098e731cc6674aeba7162bac152538f8492496412350f18bea326a5ebd29b18f52b962ae8bd695c704cc06f811695c3145c28c8ae115ca15745714d03a71e33cc1c88d02995732ac8788cb4a74318642b9539fa12e1cb408352598a2e147492c53978296132a9cac10d05494aa603b92a8a7230a94166929b827e4a6a575d397028e4044123497192e24e549c88aeaa73b035c9cdc147032d2bae94c8c9495d32bac5745391a72a4e444b885190a3a095412b81d7192a065c0a0926298e731cc1428caea7331dcc17053958baa25c42d38247272a32549cbc14701a2065a9cac5d50b4e)) (q (ReplayFast.packedGroup 6 0x4cc70280f102723b3c09d8edf1cc20164098800f1dca008400d80270f660e841d383ab1db63b6476e833700a6502408087a10ea20d4428f85211d5a3b840e381c5277a0fd414b822f15d504069e782b71d89003e6e0801b0242003c09d8e6104963b7a007c101058e3ab46e0800f1dbe0ebc265814502a23814767828501ba06d621e8104801f04840808dc100a2037401481b5020e1ca439687150f360a641e782dd1db20e4c2148355069e3b6c28f800f074622742bc8ec50a76073a14ccdc102020a640908029036a4da402880dd017603549e88edc836b11bc76c8ee107524f7a090cdc102020a6469d81b5057612e476f813b0c1e0374083872d0c7a0144014852d024214c49cf93d1275a0e3476e8ed91db614ac1be857d08860d72298d3eb1dbe031405e8e611dba36140a085310a923b6a307c05101ba0e1c1d693a7273d048623e8d3b036a040406e8dc1057612e476f813b020e1ca4398852d27d6048408c8e048a5b037409d81070e5a0a64028802901764f449d68edd1db214ac2be844d06b912e606e8029075e499c76c84b91c0a04cc08387290e6204cc29444b9875e0a6402880dd003600540a2807b017612e49cf83891b1a3b6a25cc0ef1c5a020400a83af0036051403d80590272398476787950a5a032ca098edd1b0a11f42498edb066e1e4a15dcdc11986331415d8133027604e47028edf1d9e4fc496542bb9a7606d40808dc101ba006c00a8029020e12e405d80c5017a398476e8d85075a1e5403d8edf0282152476d8419057614c22a4ce050e521cc4944453180360054014841925a20df225ccd3b036a040406e8dc105320144014939f070e12e41e785310726500a298cdc1020234ec0da84b9079e0a6406e8051273e0e1c08387290e6200a476f9403070e00a46618cc507123b6c84d92cb0a52381225cc29901ba01449cf8387020e1cb438e802919863314050808100fe38b46c280ef01ee03d4702865909723b7c84d8edb07164b3225cc0dd00a24e7c1c3810700524f449b28edd1db6106415dc54906fd06d614c8101058e3ab46e0803300a2037400d8029036a3b7c09d846f1db23b841d4835b079e0f9c76e80c5072e425c385872d0e320414050828500fe3b3c6c2860f1cc10a6602193c31c0906d608082c71d5a37041d781b5268e38120dac13301ba06d40828281050a0aec76741b58f9a1ca2080c2c71d5a37040da81010206398425c8d3b02de38b477080ef01ee03d470282990a623b7c2a5c14f099514c614c8043006601440148cc3198a11bca028ed907ce0d7c76e851f0a5603141cb8659212e1c2c39b8749276e3b142a58691251214c476d44b98042006c06880a904963b7c2378ed905bb0fc4770424b875e1cba0dace611b820b743c28e05058e3ab40da93eb24fa036476e80bb0266010c019805101ba0e5c84b872d02120a0414290751d9d06d66e082c705ba1e14702927b1a763b8409980431d5a00cc02880dd029e053476f8ecf05420a14084872d0e9a092c0da922b0a3e3b149b2889d1db5092e028809b013a425c9d683971db23b741f38aa909722ab2120c2410b36092a93dc1331d5a014406e802100361ecc0688fe7029e053441682191dbe3b3c14281090e521cb4398874d24563b14800854d25123b6a3c2c01b01de38b40b78e611a7605043d942dd80e60e1c1d183ad075e0ea476d8edd1dbe3b6409d82991c0a0b747304299875e3b7c09d83a31db60e1c06e928705310b760198051004203bc716816f1a7605fc0548d85079e501a163cdc100660144010801b058e38140778e2d05ba39840a0927b27f61e140b78d3b1dc21ecc068817f01520fb4a0b83a31b0a0f3c76e8ed91db6501e060805ca7f7050401492751db211bc76f8fef875e132a3c2cdc1058e381493d93c31cc2050416e805101ba008400d801506de4e7c76c80bb00f63fbc1d68edb1dba1e1406283cf280d49ee6618cc5027604e476f8ecf24f64fc624a9412a78700a402380451db63b1409683a30a9a0e0293ec4cb1dbd0b761638e05070e49f476d836f1db20e4c76f81450926130a163c2dd1db60e8c1b78ed9058e0e4c1c88edf259b3b747308795829e03649f542c785ba3b6c6e08133008600cc02882c727e21e523e6c7310a511e5600a87cd1fdd14a606e8116858f0b7476d836f1db237040138edf27860b1c0e193fb0a52147c23783a30266010c019805101ba00840148cc3198a50341aa87950ea21cc43859419045e02a4966941b88fa0462a0ccd3b018a02f476e92851b09503601083cf015234ec1e98edd1fe23b9a9fdc133008600cc02893f181ba02ec964452d80de1ecc06c8d3b07a63b72163d3c30a5a370416e8edb06de3b6409980430066014400a828104ea4b1c152872d212e02ec1638feea7870dbc76c8dc10266037401381c7050250329d3c0c51db90d4e09980dd004e0cdc2379365258e0a040e3851f06a64a1c3ca536581ba1ca4943c731250d0b7616e927d87120dbc76c42dd9b8204cc01982dd1dbe49f42428ee2a5eb0fb4770527d875e010c02880dd0036005408c8737212e02ec03d87cd829e39821b7c02924e90b76013802928324a24399872b0266015c963851f0502071a14cc1330086014401083ad07523b7476c92bb278634ea029c4051dc501460288ecf03da3b940f28ead03be) (ReplayFast.packedGroup 6 0x3f0486e8463007a4d2401682cb05a606dc9e053cb8d46117440a53c3a0ba3e9e29a8fa70a71437629a853907523e9c8a690dca783048c1735317a62e1a5a214c66108513ef60dd8fbca77f14e49a081c2a76f17242f583bd2216108495e901707f54ec61de85c922164af41fe53ad810e02aa400d04b1002201a973c27125ce03a47e4925505494b9e13892e7038a01d40fc9394a75302d421150b3a20a20bc7eb8f970cca16e485982ef0c6a162481a53a78b72199429253a587821382829c65704ea414c272524b8cf619743c487870e063e5c92586b2a747137c2708469079a00b29cfc467079613729c9c5eb084d4b6e2ee85b11ad2158c96d536ba6d60a1a373c6e70b464a1293ac82f0b1249d29c5c46110314e1e1078faea6334c642fc5365804608349d252fba45a35a2572c26725f515862b18ae48abf15842af52578a32495a8e5c6ad239547d635691f480bb0e2402e41cf826a073a981c4f72605466627e9198a23b1ab488e5121809e44828cdc66723351a162d9868486ab19ec1aa52d18b2a4e8a92fc06925a116162c2925e9ec304dc7b0478580961e12298c4e70a614d1e09c93c080a30304028533781864efa987c0c127a9476e28b91daa02707d480952f581824f32390c0bd0e414b1e09b92c6a29f19f48a750db81a6436a0d5c1fb03551f2e1d187ca8a530c2c294435387860d4a978c3a927ad48ae0ed922aa5c716c497152cd8b2a4e2a6c0c1451b01208e2f18822a5971714987522983ee48a2209c6810825204e0998812901f1a0440747ef8bd21fba486c28312194af604293caa577051c93b5293819a4ec214fc041053d405e1ce9016a51303249c3528786524cda3b0c6870ec1469633a91a4a2c30e748b0433f873e0cfa80ac39d2029401601e9004a50b0c947d7479b84ea1e6a941c30d20514a063bf927da0b21352143c663050d49ee85a883b0d6949d67eb82eaa4df17a497744d382b2134a8d6c30f235945262f49148a4cf50042a8525d8a0a134a929c3c1238f139c2705193863e056497882eea2b315fc2c1925ca24f0fb431250cb83fa432a86dc1f7046a098a84dc3ad0c3607fc2be503b829240ea080c35b02020d7a83ac0d5015906ae1d481aaa0774ea49f34f618906038c08c4edb808604dc3874ed98386471c0e241b183c214840cc81b09d8b033405c93b1224d3ab62cc84269b330ea49294d8d8b96188a6c4c0d3087936162d185ab085535be0e2802b24e9331619d835a98df036488647cf819e02e23e6c095012616b23e5c545082e0dfa3cdc27300591e6606784508f2b17ac1de85c90b591e4e2df83b707a91e160a090da8ee31ab48c9475184e609d4834474d876a0f52342c24f2286183e81d85fa8ad70e7c1bf45498be217b451845318782174c26e86430da114b62e68d6e8a53402c33984bd8b361b4225cc147021a49dc07684e2892b034421ec0871fcd10a634284ab22b10d5632e917686a702941a8c211012d0d3e6cc8f6f080e3d8216ec5e70c450b1e7cb903e857706b4756429982fa138214bc391066e10149f9428b82664a02125c35b28020cec21041cf85c24af43b841c786fa4f6c1c0412181ee4a0a000ce610002047e03a8d888203173c29a40f383320732075c2d10151016601b8391212d00060008e6080af0e8403d405181064f4a000c00101da03ac00d8029198633140a380571dba01649f587b31a7601441cc8391072e0e2c7728ed91dbe3b6c933909b0cb101460748e2d01ce38140658d85010200c405d804300a203cc76d93d30e461c3c09b93971dbd03ce0748e2d01ce3814018804300a2037401493971dbe04dc380871f0e62490408c840308fa0df202cc0732736000202bc001002b051c007c0d9032d00060948e050086003c77280011dbe0e6c02c8dc10066014406e80151db6120c73080571db203cc05d913e80af000476f800f1dca0e6c6e083531d5a148402b40f3801e3b940008edf073601646e08051005203cc76e940b074a053476786951dc20f9ca02845706ba12f42f9851f0ad61f3a079c00f1dca000476f80591b82010c1cd805100423b84a088d3b24de4aea00ace05001e3b940008edf073601646e08015073e0e7476e8ed908de03cc2408ee281e73b8c28484bb24de1f2a00ac0010042006c00a8027023e3814079802906fa010c0078ee500023b7c1cd80591b8200cc02880210036005439b873b212e1e9c05d807b1dc612040808edd0832361405e8d3b25ea02a2080c39b0a12398425f814d0d2a3b3a079ce0500b214a2000c0011cc103c6067928480a703549c940019dc603c476d80531c0a003c77281c71dba0e640a780591b8212142028001074e3b6419b836b0f2e1cec4094001880a12140218051003600543d9807b1a7602ec06592bb0002361438f93d281e3014c7028043001e3b940e38edd0732053c02c8051003600541d087b300f634ec05d80cb2576361438f807f27aa3b8a029c14f00a631bc76d4053801e3b940e38edd00b237040778e2d00660144029817f1b0a03049498723248101660078ee51b82009c0988059026604ec09c8e611c0a3b7c76780ef01e638b40788d3b02de02040908ed918de3b6c19b81011dba071e1d5879482430e9c09684c68203330c66283d327fa1c6c3cc83510a3e148475681c70516125426040f19b82)))) (q (q (q (ReplayFast.packedGroup 6 0x14424dbd4b5136e3bbc49fd287127d26de94389b6a0572be459494b5295d3db65b78c1513b22cc44b08eef82b2511c3ee87451f251fae37d87eb02e925fe943902b089e13047b647eb896613ac37d83ef0fd6096c4bf824f13333bd4733893ba7ca4432499d13723b1200694389328fd712cc37d83ef086e096ca63824f1dea468c7774357a50e26620bac4eb07de19cc35494cd0fd6173429683571312093c0ba895328ae2d9a0baca1d040e16dc34586a504de0edc0ba880125da257a3f5ca5d143a29ac98487eb02b24a1c49d54cd89d653241f78af71262054c4d054cb8fca14427e9c437288e3f4c28854c9864e14a2a63c987218e4a1c4c054c5a50e1152a61c37f0939431e21984f7218e52c23a0c2db0e8145367f783af2299452e8a58fa8a9834a1c55051318cc2158c2d894c10d3a0b54151913105495306412881f21da1eec2928475035203ec15454bf9e5a1b0c7b654bda50e28caa5dd2871569412e2ed855d0cfa412a400c5150bb62002a5cc4b30cc2513c2b1913321da18cc4128696a96f4a1c5175023865204bc3b09023093952d621784f729692c169438b04a96b1f4c7d154b3807e00f429c513181f606a423a91310a494f7e9ef942aa26719841a69133289d468e9e483ab234552c627b9100a8d31f44a348b2fa5e62cbaa57d287160d435e33087bd0fa21a7434d85570c66435c299502b86521a2c3b0902f025e408c81554ad865204bc0c954ab898240bc8a8d37922a150e622d9438a953067412254a787820ff2a52c20f2909178e28a85e307721642a51c12d08ca03e2985cfeb069a4c2aa50c4ab1f52520ea418470a93f1a44870549d8ab62de2a24c1c1257251248eb46938f7a199c34f85131fd60d3440b869308e1526e1de85eb0b9212ac9ae8fa908e211d416a8557068e03ec6c683fb047208d415054998c9209dc191904102ca438c0b09042a92f1a4488e5495a57a1092a49c2db152152469ec80aaa87720bc842940508ba20d43de88370f5a50ec1ec548f8b4a1962a46c3231fc5414e83d820f06351c5e13990528c6f163431b82ea8dfb1bf438b548ba6ea3742181c307060609c418d54898b9e0feaa43c16f1a6552160b49040a907155c1a38532a9033f5c842845d28ff05649ed547d82aa1ffaa3dc04d009e1552a31c5ab04891d5e0e687570e6d50dea319436a8f301e40eb4479869a11e2a3bc15509a951d60ce81d6a8e705a42625471864a462aa37c31d0ec22982a36c033006e11e2a35c55728c951a62ae867d0d31519e2e78536a8cb27fc50191eb1415518e0aa84c4a8c31a2c19493c71429131613b84c49f5f0c947d75285841e4a12a2fd00d022113861e384e082a7093ca2b41238246054a626c46f1d31208e4118c4ca8bb0b6c906545b825e0632a2cc0110e6d515e04e825b2897512c69e5455813a352a924c4a710313eb6924935c82eb02741038159288e05d43ec80fb0eba3eb415350bb82b2511c85d82eea62f118432c4fa98cc23ea2825d3172095514e2ba8112a8a341547d893db89aa163c177535d8cc24f6a3b2d35d0ec94836133920ca89f0d34971544d810e05b2a25d2131ccd4b96177815509c11fb62d8852525ca1fb431a935da10a3f5c9ae53cda79a5112a24c34701f611e2a23c15928093ea633f8fa8851318d41445445824205b28a6c0750af91dae6e193fb1a4d0d5e147942b257214d41ab833d229a1a3c8ed47418b6e06b42b192e50a4a18d43b542b5856a40ea0bad4050e8205d2a21c661069a4b8c89884788fd7177c2b185b1069a10c497187eb0bed4f5e9a993d71b81510678293531ba150fe0ac943d849e1ffc7eb8787066150ee0b784788d0f072c16a82ca8aa717b43438552a87312ac23a446d8cc211b2a1bc45d07721352a1ac5990b560922a19c24f066150c601e803904810f461e885faa8574ae4a158534a85f469445291db067a50aaa16d1a5114a50ae1d4835aa8530ef41fe51d78cea475a7f9c5c91fe5509e34690eea84b0c8c180542380ea01bc12c54218b861642a0fc1fd04b150760f982e6a833083c13883090609462e184918aa04f177c813541786e618a4182540d8cea3ef2a05c2db1d9d50262f89076a80f4a6c0c944c5864a131418343f39b8638bc0b78d3c87c70f8c1f985aca80b1174a0252e58b624b92a02c3b709a9500e9ec80a8a53b4fd4066929ca7f7034c05653f38b2616841fb433b86760d82984c66b0b62158c22e834d076e148c98484d4897b12f418253f1903e1d9c1444fbd8b9e14cc7de8534a7bf06ec01653db8cfe12ac34d53cfa79e264271acdc91c6a05bc6a14763809e0de401643218e721d8c19053d7a402428a400c55d10014f5606a843ca7a74a6c15353d1839641c29e7c24f15194f3604a808707f94efe22e84d4a76b012c0248192a68310c476e5023a80214cc1d190129f830cac76f4aed80de02e24bbc0db04c50d0e4bb8aec836f41040b2816104ee0c3418585cd0ce2145c35690e31f820d0c015846b20e207540db5013a68215ec29943438b9a19c49df803f0a2e19640908343067a16b423593b505964d248099022a76b19c42e693b503860b9c811812720260b4a263c4c7028a0544164505da0ba075a7d7cfaf0b463e329e0c67d0bb615742a087c50d31088e2db8222a1bb0fe41fe803f209906de13b90e30a2e) (ReplayFast.packedGroup 6 0x2e6602685c90d2216b4108820d223612948ed9017113a0ffc115862096d30ba418b8f38968b0e9c2654b31893e1274231837e965f112c22684cb222601ea593d2890319239e18f8a7491c307c412c4127824e3fba45ec5c9007e00e43b288e911ce238445e867b0f7d2c1640f935c95571a243744001a52e49bc37d800109ce0f0480d8aab06522be68608a4f145a10a43b08a6c95a31bec94b4aaba4de29ba553cadd09da258c16d8a9b82063c5c9a98de693a31a2c4cc8b24933f1e2477e4001a4de00024ccc3250dd1257e12d8efc8003000494b495d8d120c7437449578cc21ad24aac673220d24fe90189f4927b0ca437549398886526a499cacf12a62fbc497c45b09560a22483c6c51649240e22193b08c6f18dc40a48578ada188a42ac5c9088650a23f5c15523b11eae8a186b30b7e26aa3b2c443077a0fea247c115091d0006330800102a612cc3b287ab0fd62b4c16d810310aa0a223d5c4b308ba0d5c3d594bb0513198416d810308ea1f0c3e0876f104e0a223f5c9f30966198416d81030fd62156319863927e21a6a3f6c15912651eae22e87eb09660d5c3d547eb8966198416d810308ea1f0c3de87c10e0e1f9441387ed0a211eae94389ec8ed71b0c77a4765922e247c863880082a72974537800102a60f5e48c89f5036f056422e866104ce1d94a2e415380021bec33083d7095606dc0a986fb04b61dac36189f505b6040c3c48ed126a6370a3c4c24f13111dae12d8faf1536268416d8103049e4f5c76741b790aa215c4948931129a1a2413b83250ebe24243a0895d0ce247d488e81b68ebf0c349c343d78df624bc36183d70a930b6c4fa43d78ed648e48a892b11d31054e3f586fa8003054c3af800107ae298a247c2d520110f5e00086fb07ae123c25987890cc2261c825946f0a911e26137868b0df619cc3548971061e4bfc4af84592262297a2a4c207049e0cc43c6878b0f121d743de8fb104461ffc175816f0c7211d2247c4b30cc2123c483904b25e6255a247c26f0d1619cc3548971061e4bfc4af8459226225521ebc0010df6174c37d84b30cc2123c339825b07ae093c3d582d506661e2c3c787d121ae1c1434e85110ac610cc593940917310f5e1eb899e891f09bc34586730d5225c4187933112be4bfc5938459226100062598001297a0d5e27b91372961000622e84b30df6198486383570d1600040ac848f298e412ca1e85492651123e137868b0ce61aa44b8830f12be44c4a5b40018966431c22e86fb1272240c12786fb04b600043618998800319cc1408cc31dbe000497f84c1091e4ee47028dc1036b037c09981b492074a1c481493984de1a2c33986a912e20c3c4af9131250e24f23f6c3330bea1a721abd0c708ba12cc37d86730ba60f5c3f68357049e24fc16a825b0f57093c13787ab0d863bd449c84c08f5719cc3d582a4927f1984199878b0fa2435c34e856316091fb6137868b0ce61aa44b8830f12be44c458247ab849e398400092be8ebf054c3d58a5d14de1bec3f682d512321a2c49f826f02b20b54339825b1312093c3af86c3287e38bc18e900902f2399a49fc26f0d1624fa3afc2070b6e056416a82a3054a06a407d93150ebe26de3a18170927f1bec339830f127d1fb622e866112320564137868b05d21bec33985d30d521fb412d8989049e26dc361800119863b3c71692ff05ca05b47309287004a1f340cb817908d617b403993e5298526de34586a91c5e332476893cd024205b497f82e5004a0234235800f29591fb60ac867312e20c3c4af8a6b0ac61fb40d4897f854640ec154495fa3ae40ec8a249598f9a51123d5c6fb0f560f5c598493f86524e423d5c6fb0f561b0c497cfaf140d1eae37d83ef299226843d584ab163624bc16a92d492730ca4817492f8df653241f789a1049e198419994690f151eae330904b165d0f5e1858fae82a71bec27587ab02a612cc1eb8939125e245c49f84b30cc210dca5c85110fca1da4a2e8ad10ce217344bf82d521ad24e625984eb15a6257c4ac492f896613ac4978939127f257c55349398966198421b85110fca1da43e889f305b6040c144c2890d3524be141892e87af12cc1eb89b71272056449984f7297924e625983d7127252d449f49b787ae12cc4db893915f22aac16d81030ed609dc19294ab26a637824dbc3d7096652d449f895f29750f5e86383d728c212cc8638fd310034a1c48843d7a18e12cc1eb88012982257e16d81030ed64d4c8a88de08ed73c3c49d8e7087af11742598661086e0edc2da890d0a221f9c3f287e30f5a1ef482a83d708ea05bca02415382a6297450e86611232511c3eb876928ba27d20a9ca6f09d61bec0a9893715522bdc16d810328820c344d5824f0ed64d4c8528dc28ed73b44a298dc882a713ac37d815312a62b3c08187eb139e093c04e944b28a61daa0a9c6fb0fd6281c22e868b09d61bec192895f136e12ac0a986a9132a271c16d810327f2510c22789b513ae10c428b8f0b207637724dbc45d0df644cc0a9868b132a275c16d86710b9a435c3eb9437265a26d24afc3250cc22424494874112ba19c42e6895f094e12ac811894c92bf1984825876112bd1fae5038277064a0c348ca47ab89d61bec1f794c90fd63db4259902b0f5624e45b48159126613dc9438b448f5726dc4e88959250e2e6c2178fd10f56)) (q (ReplayFast.packedGroup 6 0x30f6000846d155230ce33986d30df2171c6674b6982ea198452e831f14e6246435a9481105d06de0008a1c82eb00045b4817516e6305c59b8c33036e0c3c4b28eef13b930ce0008b731b7e3f84619834d187e1b343398adf05b630f261fcfe11866171c61f85631e7e4c1c7944dbf982e0f5c0db452d96e614b47828c3326f20d341b18f2487af1be42e380010ce6333a0baca0716d22e84986817507ae29720bacdbf16d2000418781751ed93726339912e9b7f310c5b44cdda60e0d8c1d2861e98872e8400084eb1e7130f67848f2926f20d8a5f7cba1000213ac3674ba18dde054a5b4c0010cc225845b98c17166e310c35a882f210a511c4b24b2f89563dfa4b0c961252d2c163c48a6e96070d34a1d47b7800213a43db8a6d8dea3ce24b0d26f0df51ede3db831d000213a479c88bd8df617a47c6481581a24ac23dbc00109d20ca478f47678a0a440231dc4e70da114d62f584430c450bbe350863a85130f040b491c6800300041778b2f0956116c141828913e90f7ea42816920a5000645e8a6d05de0f7c260800118022b7c59b87b70ba6099c35282db0cfe12ac22d866126ba207c3b38815050e144c28a8d0d19ba06a46198c390df21afc2b68534917b281c4b082ef1179258617783df000219846008adf166e116c33f82db04ce2c1431bc6a51f6218da3dfc503230d1ede37a84c10cc2300456f8b3708b612ac33f82db0d4a099c6868fac85df0f7c3df82ef0646462c3db8673061614a4814907b2686139c440887f149e08540aa816125ce29747de88050aae452a3dbc2ef064609bc1ef84c100021bd459784ab16d2220443f87b692af12ac52749398a06463c40242ef8f7e29b417749299f023cc43618f7c85df281c4948b2f0f7e000417786f912aa255c4b087db18290bbe4948b2f0f7e0bbc27383ef07822624103893910823ec49724939a07e240c51649298f7e29b41ef84c1165e12ac00086f50cc23cd418b8939160624a47d44b038aae2294537856314d524e63308939125324a440f49398f7e3ea42ab88a508b619ec3308a7314d61ad42dc883522ce1ef449c8b029733210481a4b6989da3dfa597c3df149d2c9634790ee95bb110ca4a8854927f07bc0eb43df87be0f043df9073127e29b618f8a06927f0f7c1e0901b09ce3e840aa90730f7e29b43308a0708da24fc93d8adc94db0f7c1e0901b09ce1184348812f093e40949be8fa10f7e19ec3309009031224a44208d69206a17645818341088629ba494c7030d6a29ca3e2c93108da24a21efc7c504ee0f7c3488a6d222a0c8c817804d03e60b9c034814d26a60ba44fa890d02062c946d986c31b692c966ea91f50d7a374256ccdbf0d8636f2536c7c507be257e2e98673061609dc3489115064640a483d804d23164d0c88e94b325cd255e18f846d1ad2210442490551f621c1c4ab8acf08ba51fc49449579f62415400085f30df2174c33986cd061e255c22e93db02b250cc4844957a866273a45ec46d13e91616823854288db0c7c33d86a105b6099c2c2846d0b1b1dec2c6463b8b0a18ec40b90b50b1b210c98d45858b1a16123e2c0010a56281c177c7bf0cf6246452e845d02b2514442090350b12161c94082ee8f7f000453a474f8ab6453c3e2841288731b0c71143df8cc20f7c3df812f087209dc88a8323205e52ac0e581f305aa48e49e082e7029a1d3c24e837b14d906de56f81b712c91efe1ef85f300021bd421c832309da462c3c4895e8873000421c852b91ce281a21cca7307be00044ab882f1f2e35a453a43df80021a4433083df087230fc60a8c3d15b619ec16d87bf0d6a2e8441b8835105e1ff43e88f97025e1a6434d8557094e47ac24e849f15020d9432b90670bc20c749e8854288730f7c00086f50d2222f4097852b04ee4454191902f009a07cc91c93791fea053482d874f088617ac1de8ff908711d3e19186778326063c04680b88a5700043308677077a14aa33bc5c900021bd433b84430bd6442430f9181049a10842ab8365140e239c3a782db1b920cb23a7cadf24662b6233bc0010cc214ae3a788e714e619dc295826714ea19ec8ac916716071794516467794ea19ec8c38a5c8a572b3c56f8505156510e635685c90b5a187c312911d03fe096433b852b25d10f7e537800107be09bc37a847d079e172445e84ed1a2a345c0978e1d160616ac2d083bd0e9e0c8c814902f05220b941718de710261cdc3d28f87165e10e2581c0010dea13b41ef812f1c3a345c68a88bd0b9209bc348847d140e0c8c817918b05ca0b8c81d8de710261cdc3d28f87165e4ec45f7474f964a2cdc3a7850516052cd679a8f2908de37523a7cb25166a479c59b43df94de0a0400086f50d2211f40978b990b5216942768e1d16d208643a780010dea13b45b48219025e38741e183bd0b4a16842d485c908fa0f3c78b82df1f0e046c39987370e321e9421c844d07be02e46b08d9f014701fc05e80a2887318947bb8ec50871372653a924b14e52e66097828100021bd4348847d09da345468b8e1d16d208645cc874fa076379c40987390e9e3ce41478ebf24563b3415888e71e912e6600086f509da2da40978e1d1a2e345445e85c904de1a4423e82cf1e2e0b7c08d87370f4a3e1c5cc85e70bd62fbc225844d1662370e8868ea297df0f3c1fe8f77251210e621c840b1b3d) (ReplayFast.packedGroup 6 0xc440a980010a5a1d6ca428215143a02ac04e84c112ae3572296c16b02ae0c4418d815300021b0c3ad9485042a14b450e475b82d6055c14183108dcf2b6c2188ab289c7054c0b5815706360c4423084e30d8e487c2d3948489c7055c0b5831102a605a480741758d1219620abc16b02a600041378157061613cca4281690646166c2d58215201e1b9c27180ab0dea190c325846708d205d487186e91f22107c01d88b31bb6238a0bac4c109e62cbc4a6415782d6054c000831711d2055c36486c302ea130452784ab0eb62bdc4d08931013a35749098e9c8eb712ac2608153000224644c4831f040e1aac50e887f1102170c04e899f1aba28b405680ab20ea01cc9d4802500460084044925707010d9e36c875a82eb11843488963025e40944ec851b0a3a22fc24f83a102c6059c0ba802c82af23a40b5831702a600044ed84c102ae4eb41b38af70f5626821b3c001275a130418f8367138e12ac7a1817d1d310d9e2608001149e12ac48c8a1d013a356a0abc4c102a613840ab89c7136a12ac2838f7c82af1304000815715ee2c6c498809d0956356c9098e9882af054c270867b0002198418f8207123223ac22d82ef04d609a40ab85c3133e28b20abc4ab08b60c7c33d8001116222d45a185e5207e141c36c8843108220743e38fb126ba122424387ff05be045c1b3815728b123ae1038b5d12662e32474c16b062e054c00089d7275a2a9c4ee88eb16e623a44b2809d11ae258c2608c0109562b5e6ad86c31ab92a9e0b5831702a61a2c94b83290fde1b0c4ed815315f229ba3d5cb1b126202743d54a9b8b8e1bbc36549db92c6169480d49d782d60c5c0a989d714e927664b185a51f41275e94b83290d8642c24d5c5c3063e081c4cf49338b86267a374d4b327bd0a3614686588ba30e9421044e989d21ba20bac069099505ae4c4817502a609dc0b5831d22b905ae0a9817504ee00040b580ab0ba224cc19184c11e3a351c255809d129924ce260800116ba12ac99f45d182a605d42e8800104ee05ac23080ab12662874141809d1a9e315c35e921e926700040ba815304ee05ac0558a1d28aa0a0a2e8c17502a6174437a89330982255c79a493789e63eea2e8c169240905d650389890ba211b418f81750da6054c49b86f919ca3f844d5896309823cd42558bfb187e2fe24b1c6ab08c21a444b149ab95b630fc56b49378ba20c7c10381750b8e26ac0db85c3133e13040a986ab000228b452789190bd612ac04e8cdf126d274601e803b055126ae0ba85d108da054c35584610d2204bc812849f0742132c6c0896313e9267e2f283b524c1258e339927e82eb174436986f5000205d2499c4610d2204bc812849f0742239e265814f1d011ede1a68f228ba3174447389330f6d24dea488d4892670c7434587ef0002096c50e8a6f250e1e24516844f2681239e2e88a750d160ca447349078ce64bfa473c7ef160a1fbc12d8ed6917b1a2437645d18ba20c7437387b791ce2cda373c8bd252d1b5645e8aaa8ba329d434583291e4213a637d84c58bd21bb20bac4f31e71054e0ba8153041e4a0c262415382a605d400084eb036e17449d684e9050517460db800102ea13ac0a9828320820854296c0ab09d327d44c482db020602746a193531a4d054e26281530da605d4000830b0ce624da262c1530da605d4000866109d21bd40db8a5d08ba0edc3db852d06121314553452d836e054c36986f5000213a40ba852d13b6258c04e8d6101564eb410a90408a5b05d40db8a5d076e11740a986d30dea00042748661098b16fc8c6912d106e20bc842940502aa344c350832320823d2410186d50b21054e53a852d02ea054c1868ba1000213ac0ba903104b6267c53741538a5a05d44d5820f0ba213143308277064a0c1c0aa8153280a416441c86b50dce2a9a0a9c52d02ea174426282e9126627440a985e9120d26ae29685d1063613160ba8309098a29723d5c4ab1ab513160008661098a0554a02905910721eac53947c58bce304a296c7c513561edc00084eb15be0b6c000852c9357310c3db47c58f6e000433987c5126f13ac410c6cf21321b423e2c7b70ce62fba2e8c5d100022dcc4108aa905b61f145d084eb153624da3e2c0010cc22dc435a882f210a2d9c3e28174904300045b381750cc20c2418589ab16e2450c41790850f8b1a2ca1b932d168517460008b7302ea174418e87c5174220823e2c00116e613a479c86e7a4de054a2e8c00116e605d42e88ba10dcd174627483251e3d05d60ba8a0687af1744a24417582ea19ec18f846d16d22db41eb8acf08ba27643e243d787ae05d45b48b6d063e19ec18789d7139e242422e89d982b242eca2885891731275e18f820714ba42ec48c43d782ea2da45b6846d063e2dbc1eb8fe113ae1b3433989f493af171c2ea89d913ae35a4855944e837f06fc0dd81d696df05d45b48b6f16da0edc236831f0002081c2e1930524c217641eb8a6f1fc2171c66e86cd1e5219cc1a68ad69867140c82f43d782ea2da423689f50da60f5a609c56d24ce14ca5b7c46d063e2b3c3398b6f1fc21b3460985c70baa305461f89ce96df00042368c33159d2db6236831f0cf600045548b6708ba2db418789371356056410387ff23261dfc2c3927c96db00042368aa90ce60c7c61e8fe10d9a2db42e385d516de26ac61fc24f25b5))) (q (q (ReplayFast.packedGroup 6 0x18f482385b9107e2f9461d87bf1f9a415c6038681175e3004540483f9482411c50485b90cb61914321883f09f214142818ba317fa049c8828c37106e1a0435887fd063a4f44824483f907e29048238a090b7219d432d86430c7a2f4c7628bbf220a415c4178b851f2e42a46008be0907f29048238a090b7219d432d86430c7a1efc56891870d0220fc5d18bfd186e30068f5837b0bde457c1d7932a907f29048238a09107e3004216904714822824882882f210a3e6c1d991870d021efc541918114ad20fe823883f0fc6143a3dfc6830f7d411e3398a8e980316e482b8a3496e717748404ad188ba4cba53ecb731bb529065208a9094a315646004a418ce62b42504ca090cea29ea504ca090cea2902504d04714fa000450486750c8640c427f84fd145e049c52846d58cb6190c36a504794124bcc8234127a3d64cac0938adca0a70f04272504ba80a407483050478cea29fa5efc033006e11ea52fc375094928265048000903340bc8ce8818941329f433a864317be29dc53f867d1f9a178452f9047141240c427f92e1145d3d162608f44a08f0c7c81a903ba05a478a5efc67514ee12cc53e86750cb61eac9378a788f5719f42d9855d264d06de31e81b6891f04bc3d544898cb618f43e387d10912123c34d4a7d8cea19cc53e4bd98bca141436b4b5197b22f942ad8bde8ac315845a847838ce629222b4c7830ad140c633384b30cf645ca815c4c11ef9098e06b8262a04f0eb49fb502385b6198c34c4ff9898224a27fac4af1f392e661278b989fe710bc27d8403079e12a47be8f751fba344a7f5c4fd1fa71a0c4014fd18cf61b5a7e6c4f9230d3efe33d84f91f7d3ef6011802702d93ebe31186270b8e1bd27d6c1db21a11d5639a875525653e4632c812109b205b27c6c23326913db61d3803f009203348654f439dee37142378eea9e4b1bd43104f23877a110c1fb4f178a123c02777c4430bd6424276bc45f0a02423a768c1591b0713dc6c148b38a2e22ca767c6ab1fe53b3605f93aa9d8b13e499a49db80c2497a42bc5c510ad19ae35589da8a4f19ac29345438d02150a3b2c5c90ec938162d394989bb719ac7f54dbf808a4b226c0c677019a064a6a3c5bb1879349e31e909c9a270eac22844dd8782174c26e4cdfa57a3f2c3b24cdd88861082667c42d0886142c27d8bb69887011c021848a91631ef43e888b097f32fe488245cd8b9a52ca61fc09d137130f61a6874c982701bc2284bf98ab62fe23a6c42f0e9924ce355867504e624ca600c5db0bed2fe68a990449773173433884b30cc21ef43e88bb897df0d1c2ab913a978b4214a584bb9a90641125d0c0df24d52e662da902695bb1a3456e4b73a1d21aca5b8cbc5095e2ee25b7c33906b910962f5842496db13cc2704b69886617ea5b3c5e512112d7627e9174968713fc7e648578bce215a59bc5eb239d25a609b8968965f06e49b24b1b8cbe4c8a2c6c7d10b192a8621b8aa095f313fc7f24af78baa46b2575c4af0a152b761bd84a495b716642d086209567460c3bf4237844e08dc2d64aa98bca28da553c365093922c633088b094d7083c12c4a4f89d65322374c6750dd127d68ac916690ff0ef443f49db8a3224ca26ec4e709ba1b2a4ecd02d2209275e35683050caa1e524dac5cb0c411ae635c82ea93431984a1c49638b661aca362c5a30d8925761ba8344926711848e444dd8c8613723e2c5c70ce21f122c5c835105e205c842858a8f0311842728933201d0bce3c082f292af3ec438191dd05d524ce1e084f292630eb4228492f8782139c80d4909876a5082483c661228d18a60b4862926492016281915b100923ae09786910c8619143d548e98cf6200a3f9c80508a61fca471c6730616474a45fc7cd02d922d622193b6916714642b98d1a9163116ca504881810e4ef2250d11b094121fe2f5844315ba405c1fb463b8ba618ea414c69128bd1fbe2f3868f02ad1c4e33f866108b612ac38990d48f5706fc817478b8b46091a3bcc35906891d6e7cb8fd726351b9e2ad84128dab47ac8b5932a8a8717842a1452ba0aa1c0c8d093be883f4d0c0eb41bf893e4df4252416b8cea06fc15341578cfe12ac22d87c70fa2121c8b78fa882a71b9c554400182ae0004a5281528003281c0008661083e14ac527935d10521dbca2e89188003281c000816b13ea11b453a452d84f249a2000c15302d60004296869108c20c744ae86d5117a4fe43f789f5143a29bc09785a1089e28b416d849f203610c48a885498d863c02296c6611232107c295945d0ed21e2c197452b82d627d220fc16b0a9106de19484e882d7055c0a994a502d614ac29681b702ae0c3c3398779069a00040a9875b12e2258c26086ab12ae09bc78e8f2306c20d8c20f802900ee0ab49ca47798a5a055c187800114d61d6e137942d228a475c01482e5021914b60b586f5000213cc29684c112ae3dfa296c00109e6054c348846102d61bd413786ab1e72345432c8293201e40bc0be8ea289c70c7c3bc416b82ae054c35580010d1650bc0b589610ce617541f7830f09c61b34233846909b2107c377826f13a213043458329250e4bbc87187612722113c2d183850ae60b8c17283b115d601ec0c880c9253a4b720b5c15702a611840b584e392e2241a0b5c3290da9055e0ab84e302d624244ca892f138d05ae271816b02ae) (ReplayFast.packedGroup 6 0x281432d8a09091e08942dc81570cf61a8428982810c7a0c8c8c586b5106e20d43ae87bd0f8e1f4434383790956141c22d8c431f524d7440b85650ace0b5416f9009022a122c48b89a117be11c407e83490a420db43d0879f04da1c040cd8221130d12262dc8563220a177433d8837106a20bc3ef87d11f2e17e434c832b1ad110468749060881f156c8ab880e844b103c1128a090f0616e424781570cf6196c88288350fa228f42818a3b0daa290c358831d0d0d103e1128a090f06190c92d815502d22f845004225844a289c50487830b72123c33d865b0bca459c18e831f140221d443b8fe2844b055c1128a2686ab48cc83383651086126c3e89168844b141451e42038cf6276481a4157891e19ec50486750cb6080c0ab85b9081e0894455910522ee20bc2f28f970db60c745008a27231622d2112c40f1412055c2478b2b0b720d52110c22501860882207c48f02ae40c400043798c522932149c3230c51055e3c1848f141219cc31e8293063e47f4421848906f229642558157148222ba1bcc48f0cf60a4c18f91fd10861f4442090550f7a21143d887830406282428986730cb61914321863d025e492452086970d36155c2b2856705aa0b7c8f582cf155201340ea8893112222bc51b855106ca0de43f58a6708ba4f2c1dc826904d6103c26b8411018205743dc47eb87823f647d047b98f7200cc01b84768f731c2c37f834908e112263398a85091e0a4c18f91fd10861f443c1867b141219cc32d86430ab61a5c7d4924914b10a4e3c1848f0cf619cc14991fd10861f445ce832309122964314c65b0c8a190c40c42938ce6284431e8645063a438c3c1848f040619ec33a8673231622443dc88431082122482a8a59205e18a41498a670fd641ea3dcc67b11d21b5c54588b515511bc61e08fa102ce058c2e486750ce6190c320863f0c7a1bc422187950bd60d0445a84a5244a012460e46e7a10a45c2229d4b108a62f62101c6e7091e2824339864317fa1ee40b4925b0ff6080c45c88b72919080e33d8aa90dae21143508513146e52141018b668ff705a4a0c886510d252323dcc6e70ce629243738673144619cc5fe84f1091e0c8c3fd918b0dce19ec504863d0b760d34600894f095630cc5208c1f184a179c3dc494f8b762fd44e5894f1f460edc81090a0980304bc33a877d202e3d525fecbfd0dce19cc524848f0cf60c7c36d88470e0a00045f2850c97fb1b9c5cec67314211b9e5049105173a2ff4504848f115619ec3398643105e3e5c36b8bbf0dcd2ff6247867b0c8a190c31e816924b62b4441a882f1f2e42a436b86db0bb2179418e8a31144e4c940ab8a28973b30045ce8bfd091e19ec32d864506463e948bc87e908be055483d8293205e28ea600ca3d173b123c33d91871436123c33d91870cb628245ce85b920c2473441b8835105e0c748768f971bb61b5c2ab85e50912298452691eb14552ff6504848f115616e433d865b17fa461c50248ab8cf622aa5fec67b239a0c7c5004be5896600025cec9d921511fee854868710851b9e2f289fe8d0f1f443fd848f1412191431e86e70d0e453a244c48f0956116c24448aba20a20bc7cb88aa965717745224a418cf623a49168b1a915f179c54547818f02179c2f78bb08f032a042f58baa891f411c5388a4112422824882882f210a1e044578f97091e300427f84fd173a2ff45f948af82b22f92247d047141229045388781220a20bc7cb848f0d0613f4455c31f0db5123e52b9047141229045388781220a20bc7eb8f97091e2ccc27f8a34891f19cc2478643107e23aa3c0ca4114e2123c33a86730c86190431e8c0109fe13e427e8781115e22ac5848b2b163e17ac3788bbf24b6129476788b50126058c60ec375217d1e065388a41180213f427c84ff0ce6190c3c08bf3180f0c8c475478182d21e0492d8b909803291c8238a41141244144178f97180242a45414c01a08e29c45208a09220a20bc41c8705210a190c286917f094e295c995938b146a52c45324bfd9482190c093831f20ce30725f2c4f90fd12cce18f8b3297a740b48404baf895248525d1c179201129065208a909667420436d8589248d2906937848e907f496c5df818922151efe1a3859188b6164223cc45d08f11df6321863d09491bc692d818522162efa2c8c4a908e10ed635085e5076a16443be884523ca0baa247ca470f7e2f9451a8a411512177450490470c861bc41e09105105e3e5c272848f107e1a0c81a8169063e2cca247c48f148213f441fca570c861bc41e084e514822a245049047220a20dc2dc883f150615645e946f197ca123c5208673174613f43788c07126e2eba378cba314821b4c33986f117ca2ff45a3844f086e13cc7bb4bfd8ce6190c5df4ba397ca19cc3218bbf17452f96520848f09fe29c25f0c31f21652f4e2ee86430c7a1ff43ef880f0bee0d9421684a5030a108a247c48f208d2efe2798fb8891f28248828a41091e17744178f970dae1a0c52b8a41091e17744178f9721020c7447547bf8f7e2992568d1051411123e5048673189e16e452086450c8618f435d882f1f2e2b445d78fe5207e0c742478c0695a330ec52086d30ce6313c50485b90d7620bc7cb90a915021bc43df8c23107e130460384a91f0120fe2f783c70cea190c31e837b23024cac1d5915e8f7f290450486750c86)) (q (ReplayFast.packedGroup 6 0x394977859d25fd0d2e3b58ede85bf1bec8bd4293877a3372112c19924da48aa110c0451f59080e9438afe836f4a1c51340e58ce606dc072419b85f60dca072c0e50525055e0cf821681cb03942478a090cea19cc32d86410c7e080c0008be5044a16e435d8837106a20e487687bd0fa21c149d385230d2e1a740d483470c660b5423a80fb0542066c2e4834b02ae088484d86051d9e16b41e184ed014e0fe2110c203091e00045f28225141216e435d88390e0a039441b90ed0cb620d43de87d10d3a4e9c29183470d2e18cc23a81a905aa03ec150819b0696172433986f50c8218fc7c482210b5a0f7430f422181ca19cc37a848f17ca08947c184c102ae080c32d8a090b721aec41a87d10d2e20dc87693a703521a7416a87bd0c6611d407d82a10336172429183470b42182c1fd823904420c5a0abc203091e2f940008225141216e435d86730dea20e43828157263e189a0abc203091e2f9432d8001044a039450485b90d7620d43e886970d3a0b540cd85c90ce61bd433e8fa910721c140ab8511085a18942f382df18090d2e2e485ab264216ac33986f50b920a0c98f83fa85bf19d432286430c7a04bc167889d09490a0e2d185c90112029c893422582ae19cc2478001044a30b40728a090cb62f9422e913516fe080c276828306ae2eda141c5c90cea19cc320863f0bd6110c3ca885510fe08ac14e42258c8619cc504815701ca123c000822517ca080c32d828318223ea4412881f104e1ff43dd87050b220d1c66782df0bd6179c4118bb685bf0f042e483fb0c8218fc76793d905be08ac9a242df8ce60a7637a86248507039433a86730c8a190c31e812f2716409437a81bf059e4f94886889d1d4d08965bf8bbf0b76376c1a68bb70fea1ebc3a6420b8822376a0cdca090b7203940ab848f0cb6190c53e819b16f24f1433e88350fa23ea434b924916c9080e101815714b6055c546812f0c86123c9248a09044a16e407281570502196c31e8283106e20d441790ed0fbe1f447eb92e30a4a1a5c110869d006e0d2c31a82d520120c740f28a1311320b7c1758589041617e43a482510e150a0e56882248443196c32286430c7a4924097832323c21a72101c673091e055c0728fa9103e1c0c5688a9281cb123c504856302ae0394112828316f6156c6258be70aae080c60591eb04422eca072c29d044a0a0c32d8a09091e055c1bc819b05020a4c2dc869f0ace15942ab851308ba0d348308203209620dc41a882f160643b43d687bd210a149c349879307b211e4238946d1f460394062808102760db408288dd0e5a47ac38e88c3013e102410d890886f3159c2ad856505022de447c88f717c60db61a6845d0b7241848258837106a2c0c87687ad0f7a1a4c3c983d908f211c407280c50276449214ec283141208942dc848f0ab6055c339829d16f230845f18c3917ca1aec2458837180a1eb461e893717590a7633986f5050619d431e85e70aae154480b8a090ce613cc7ab85211d7e0a7479c43558c3e188406d845085070a4c1418a09091e156c0ab83550bce2a1a1aac48f0aae0a0c1128a09220a20e438283550b92187c0008be5263d0d5633986f48527055c525428382ae123c5048563151909b606688e0844b19cc0ab8a92844328242dc848f220a20dc3d68c3d0001066e0ab92f31449055e247822502ae066c27f80008337066c339864305260a0c136837902d20d545b18b4915f6049c18f822116ed0d560cd816905261b4c33986f5081e0d5418f8a1086ab123c112864317ca2824339835509ae3024110836c89af123c112819b0c862f9433986f1107e3d12207c48f044a066c3218be502ce058c0b48293141219cc32286410c7a23045858b93063e08841aa836d0f022eac9c59025025e23ac767937d0ec60b3c1068ffe86f3496c27283c1169109b60cd864306f20ba40b484e5078209b21bcca09220a20d43e88a09091e0894149867b06f200048228bf928d50de6504819b0c860c7c859815524b613941e08a1485070a4c24782250cf6282432d85bb06f2418441b8835105e20ec87687ad0f7a3e5c38389071bb6155c20790350b12161c14194650d7218e4985832e850728242dd819b044a190c0b4828324b650648508980881f0894504848f06f2418441b90ed1bb6155c48382930336191418e831f081e51949928a28881f066c321925b02d251921bcc3cf033619cc3218bbf06f10db66048bb1024e31221aac67b081d09b650a864324b605a44fe4221891e28242ad867b0cb6190c31e8354840712ac245419b833609b450485b9091e080c110865b0c86492431e812f094a0d941b684d70cf60c7c8b385e51455135e321812f15ba2982245c34d20c2458c8cd440fa5f62c6a101c2030527123c112815709fa0002101c48f04da066c1128a09063e293410191050b0e20bc84293bf02b22452136c1570ce609b42818a5904da0a4c0ab850506f319cc51b436d8cf6103a149c48f025e1df41b2864324922824339865b15ba19ec8888a850ab6493a136c67314cd066e339819b14ce08861128157091e13e4000419b833608842478a09044a441441a87d102ae140c282865b091216e433d867506460a4c8c589151452295458188b5143108862478a09220a20d43e881570a06141433d865b0c8627fc50186d51416156c92486968337) (q (ReplayFast.packedGroup 6 0x19544b9823911f20b2c19186550ebe25cc483836907b20c524bcc1f120b525ce45c89070caa19049e9831a8ff3338c30c8ce485870b0c3fc489d83ea075a161c6490caa0b0c1668141032e01c444e42c38586047c472496d80e601c42b3494f999232cc10e8c5a920f1d7c483925926b623d2483c9070286338c0fd889d1929241e3af859d0a2e165428e88af120e149c792490782861d7c0de889d194a06f4457859d0b2a159c1d6829c916f32b42908cc68927146428d84930701050e0a1851714fd050e28c8143150d0da66d186490caa095411c905b116e0b2a0a1c143120e22e437a875f0aae16542ce861f0ab6146428b851b025e303c67288af196e148467a83a506ba3f2c2218cfd06d22ed2483c9070ebd24dea4e8b7c9213087462c49078aae23d62ca859d1e4923ce4f4855b13cd050e2ab85950ebe167479286f502861d7c2ab85950b3a187c67288af196e14849b68cf482871d7c2ab85950b3a1bd430f81fd0a2e146428e8c45028633f429e81d7197d050e28b88f511e6036c0fe86490caa193c28c8641073e433c8658143224122e628c851d1f1e498a45bc6490b4e19542ca824511f2095416788b7025222e247cc5a70b2a091412a905a91ef381418a48eb996e332c10e8c5c91d332dc66b828518f123760fa905a9183192432986550c9e19040c0817d223d15de28b851900e601c42bb475f8ebe1be446088b2918717d466548c18a2e146453f8559150d22e60c59118916f192432a85190a3a075c0c348af8a2e147411988ab83ee071244ed05b0ff3192432a87f890bf32948788c908ebf217c37c8517188e14643af8c4a90bf145c28c85728ff30b2c0c082ce8fab32cc2908cee8ee303bc9c7475f9512156c68d45418cfa197c2ad91570a811d3e1d785768a874f941d5845486870d0c5f344a1875a159a1dcc97912da156c4b9430795e225ec0818bec85d3166c2d1862084fb00045ea421587564332037c2e900de0c8c3ea814902a221a488a81f30d2209dc871812f060e09f4a518215094101be19187d505d205440a6807710d24454348827721c64c94097816502c212841dc806f0a851a6e3a78a3e883f13b4751406fa22a21a40b2869104ee0c8c871869b223606743ea81f3025e0ba40a881610942107c0a6806f0ebe507c21e885f0ee21b0c72b8e67043a34ca3b8ce591a6a0874735474f800229c234dc691025e0c8c0df87d489431a440ea87630941150e276852b8dea3a8a1dcd32d16610c8606b825885d31a441918277222a1f540f982e710d2438c47184e907721a4413b832321c621a488a87d503e60b9c07291d30522238c992812f08fa0ba427686f51bce38747a483211025104e2e093c48773445443483230faa07cc17380e51c0a1a443b8827721c6525c8208165223607540aa84650d5a462c16a81cb264a04bc3a7889d0772197442f867b228620dc41a87fd0fa21a6c253841317ca290a209caa70a850ee65328a83148e412c1dc86810cce288451a852b0f2a1fe454484132092155ca068a7a913b445443480e51c0a1a443b882770646438ca4b904102ca446c0ea815511c61f5416a81cb264a2a143568a49151e299c33093c1077250145458a370f2a288a3a7c6d3222a0c8c3ea81f305ce03944348e050d221dc422c827721c6462c47182d5264a416441c874f0fe229cc5248a8f10ba299a44cc737023509f613e81d6912700ac0ea837e90ff164c7564877872a44f2434c3230faa005c88a81f303ae1d8413b806905ce21d407289d106164c9444b887d111a224433d8fcd00012196127888690bf445419187d503e604bc348874f265a1d84274841f06164de48a88b3084970ea4125474f864609dc9928c071322261c432869104ee0c8c871911509f21d3c4308e05292e487c820845902aa0594268911b20b2075442390a913c91d3e432911506461f5416a81cb0e9e487c22c898310bb19ec27c866117ca1b9c99c474f8a32145c702885d0e9e217a432ca71000226f241fcbe50d3520f62968fc4904716fc32e855d266644b240ccf751b3a101c7b248179b2e10347af47fb9ef23da42038da08fd717c41de842a8f73018403284ca8987019403084c28f6317ac0278049077a427a3d7cd591c9205bc6ef479f8bca3f423c9c5eb25bd1e0e9cf8fd927451e063c084fd0a0630523c0cbfb09f22fc23b5c04b009e12923a6ca0d0e9a05a482888871fc51d361918a0c8e431a4413c86588a93152478546f188fe120c70f46df815202b42e593d88dab102c3904057809e015a35cc09d15661ffa358c6f9220d1a7e20184fb085e113c7b7469d9f42168445e4693a4724ac2343c31f15c919ce80a849c8c8b1754186820f24361b4231fc2f50599061e1658187059d18d63de94ca8c5f0e7c1c0460b8d56523c272460588b61a0c17745bb8d021b7a2dcc3c9016e10aa2c8c3291555159e28c85170af1159641e85650c5e3eca2b2d0350c5620f22a8d059108e1f7485a8b328a4f07ec0e2427d84fa084c1834523a7b2029a289d1851f69135e1e5834487730ee492e448f8b7e470a245c087005911e6355931688eb17cc37c44718c7218cc3168445863e45644fa92750d6510461e084e70531103e5f28c410952303a204c18f011a064a1ecc0e5007a00ec1534379888a4d821b6cb95173d0d5e072897e869b) (ReplayFast.packedGroup 6 0x33c40018c750c92194c32a86410a12325c67693ed014d04160018c750c92194c32a864102aa029e30585a50b2a4afc27684eb004225c41fd91af1fcd001625d8be5097d000e64b800318b203440d54003839a0014001816f190e325c04fc6490caa4dda006c0d7035500160e68cd101f607a40f28cc7116e32c2001c75319d607346688139000631f406f800d18b2027c0828005018e22e4663409f839a334428b851d05020a146588cd9047a0722006c00318fa037c3a98ceb039a334409c8517018a00140828281050a4d9c658400581be010c67581cd19a204e401985190a361ca43968731212e0e1c1c58ce928360e02001c75319d60734668813901f600cc32a85190c82012c47980030ee61cb4053800518ca01043858749013e32c41538285268e041464380dd001a06bc0d9843b18b20874663892b05c221ac47a443b8a3a146c01c848a813f1d4c67580a7006623cc0e68cd10272001463280410e161c64001872d009603ec2ce85170b2a147428d803d116e331c21d8281020a037400380e1005a321c0438c59013e08642938cf30c4617d448f443b839a03ec45b8cc70082334409c80330a2e14749ad81c919e608649c040058ea633ac05380030e5a23cc02581cd19a204e401985170a3a10ec6638005196200f43b88c8701c2041414082ab26b6072466c8cbb19e6086411e88f718b21c6447c400580061cb421d8cc70ea633ac05388f300960734668813900660a149a38105190e001400687710e1600e43a48c59043a06ba21dc1cd19a203ec45b8cb1268e061464340a7818231940bf8c9680071d4c053875319d623cc0e68cd1027200cc84b80451976000c03c905a800700cc3a98ceb11e607346688139212e0104632804719d2000c38e87a50a32146c1bf8493080633b46788509088210ec1e78907013e4fd462c4907808231940228cbb0432093c1368cc691e70e1c1cb838b11e633b247cc0810186027a3a9cc9701b206aa0e6cc97039a03649584369829a428a0f9c3ab0995073664b92b111f2331c0f98753039a029c38c86490caa03440658c5918ca241c03f809f02de0da4643475383e632ec47c8cc703ba029c0228753006605f46438181030631f46328133236a3b32483c5170a3a086410e9255196123e61dc8c96814f33ac06380c1018a331c6328c59014e33620f9c1f320b51d4e1c38752839b1ccc48381cc8ea7145c28c93dd1a05073665d87530c92167428b851d11f20acc3768cf5121233cc0f081cd033232c40fc81c512e21bd2484ccf10c92167467a85a50ca6145c28c8fe927ba33ac1d183af19d2108424d8ced08fe101451448f98e6623e2483c2b711f32b8c63e48f7808a078438548f58ab633ca479c49319d122de32a8641115e0a9492c486b8a2e14649d08cf48ebf08f495e40a7810a029a2acc55b0ab22a222dec03b0a3a146c04680e900590d761ae8c988a7b145c28d909287730534808435d991e14f4652431385224d4a161cd1b19ea148465b420b82c2059482141f58c92195428b8519075e4f742b3807503ea43842644143828606ac1058ca6853b080425041ff83fe159a0d5d2b112e9050e0a189710ebe167428b85950a3214740398071038a15e40d5829d0c46035422680d905861fe44f042c38a2e146c039835d0a3a25c403881c50a3223cc49b88b70586315404e83b885871484484429d8ebe01cc28c851700e215e42ca859d01b6187c06b820b82864d7c64a41ab80e6146428b80710af2050c3af859d0b2a082c06d81ab0c3d082e03985190a2e01c42bc875f0b3a165431180d9194906ae68886c319c5050e161875f028606ac28b851904160804250924311f216742ca829c841716742ca820b03fa3c92105d24319c506ae10588f703560b0c3af88f501a608e4a0f420b835600e470282c3040206ac3af859d0b2a082c25086f521921892105c2c303561d7c100859d0caa145c2ca851d0c8230d425082a924520a720d5c2c30b4e145c2ca85190a3a16f418982e304160a540e2828f048e241c0d5886a920f0b0c2de831304160a3c47bc14319c521ae28b85190af212849d083af10d5082e16185bd06260b8c0a185170a32082c47b924319c615e425083a90b4a16541fd85170a3232bc62b8cd919b60f4c4d8821d198623e69d08ce491ef082c2de83130caa190487b486b8b4a16541fd8d0518ba33d447c88f684170b0c2de831305c6050c3af85a50b4e145c2ca8519048a21ac2bc83a90c360fec10548f9a6b231e2105ca9314fe28941058a4a90d71d7c2de831311f208641408143196a32f4655922b03324a843a343138586050c2d38595186230d4879831319c516f616182d50a2e14644358a7f0b7a2a4c5438907152121ae16185a70b2a381401e806910d6092412283092145241e9e29153229d23de1e98b588ff3314c648821d191918fe0e2828f048d0da60bc82d28587169c32a8595120e0b0c1b48c950c7e091418d831707b2381231fc2c3120e32543fc80391b46192432a851d0a3619046c78087054e00b418a80ef0c7d1fe61618c850ff2195432086490ca6182a3fcc039120e0b0c64a86550c821fe415388f68ff303ec3fc8925013200e428b815902ee1d1441d8e05167e441459c47f98a2e03ec04c8c1b185a256c88288390e8605da1b4c1430ebe1fe4483875f0c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1734035806d01fe06b201cc5f9007200f412082bb00d201ac495886105ce216c16d8f08857717e41048067007200f403586ef04c2090442c85cd04121bbc2fc892b007a019c035826110ca19b447782bb114519b62fc806b041201b42e686ef0afa019c130892b10ca3b9403482e72816227a2fcc06900ce01b40cb85f90d86132c4bc88748cb7219442c4553a172154c15889728c531b2c2ea83108bf34a5c10444aba50e0822244c4b31bc50d26103885885df040c2598de084bb39b43618e708413004c44b420581ca4bfa0d6c5c70bd2188207fd17b0af100be0b78e30802f136c0b64013805e224407f892b061e2164017889101fe06b410c806900ce004c00b806b00da0c2c427886f042e34bc102802f1122171c3538039007e17642f285e110e622143b2851910e216b435c83c702b221f2102c0ff04de0f6416a802f11220c2c43782071a5e499419741ad81fe00bc44885cd1106221c0d68859040a0c2c437831f10ca4b6c4464205925603fa0d6c06700d60c3c130943081ff03fc43a886d00d201ac036888d05ce132c16d8be51e0503fe436802f112201a4033806b00da03fc42c884f10ea173444181ad007600f445040ff805e2244186887513ca2232017c2ef0be61774255865b091221a443a862910da21647da88370fbe1d74876884b00ce17cc035825d0b661abc01d8039005e00f412786790d0a17e42ab8209040a183c44181ad0cda36e469b8db706924ff407f86fc8c5317cc434885901ca278444688830ac619e2307c03d007e519a2b2c5d70b6600e401e803f048250d412683fb085a14de307896289131594255865b05de16cc2ee803d007e21d442c85d70912220c4f091a50a6e223443685570cf64a3c8b38835063a1f4431444898956196c17784891119159617785b30bba21bc1038d2f0ac918a63148fa910f117e601e803f0bf2445c2ab94671105196e32d86670cca2784464486980ce00e401e806b0bae083c13082448957278c177887110ea41844178f97095640dc341886889570bbc43889e30be61abc369806900ce00e4035806d063a12ac8c5826110b2213c127809d0de634fa255c88d0cf621b4438887520c220d43e889e31f3a12ac43449e390e234bc177887520c220bc7cb8d6911190bbe43a888713c60bbc44649e590de11b443642ef8cf634bc333924b10de11b423882ef10da09941ec82d5065d278e13b89e707b20b548f1882f1f2e22344f289e310e5279e446886d05b62794439903b13c5279601c803f0eca21c483088350fa24d7443449e3a07e21a643488789007200c816896293c300f401f85cf0a71277e2ee85f89143040c56c489f913e158c45049d9808644fa4e8c633100526f627f879e9343171429c497fa16e3b5a4bcc03b007e25e24bdcdb3290e38924bcce89189a36ca4bac68924a125ce13783d88f572f943d549378d22039413784788b9b19c42e6492b81ca09bc4e84909873a2dba048c0b9004a008c04780910a9e51e41bf48f9806201049b948f7a43a03949f348f58d4e1ab418a422b84564622479c4f320a613b2461ccc9017e31a242fc03911e51c7601c851d0a361c722b5c5190a3615aa30dc3ad0c35214e19b836a8eaf1d5c08b463f83b207ac0f681e70c7e33020e6c5170a3207323fcc61708a91dc61c790968c7f169c28b85950a3a32b431f8c308e972f3c2ad8bcc8e1b000455f453d8c3a1bea21dc0cb032d0d8636186fa81bb146457088c30ab2158c57340038006214c06e435d81c625a206ec53d0006145c28d8c5f282a4db465288f5191a079c01a8049007e326c1cc80dd269a32741ae8c9111ee031c1b0874b1db631ec0739043010a1fe415b8c8f087648aa1b0c105190a1c6c64f85170a364e241b08c53079e020499b435d8a36326c1ae80c518a6145c9c48c9e86bb23d44bc80dd191e01146528c9b073232340f380350ee21c343ac8c8f194a079c28b901706ba48fa3b8d34d193a04dc5eb40dd994a326c1cc8c7111f2314c062885f01ba04e409d8c931eda327206ec8f5191a25e46478045194a079c01a803f0a2e146c385871901ba321448491be81bb25e464780490a3a146c0468771005a31ec06e8dbe90bf23e465288f50b3a169c28b85950a32217c31187f9048a277c2ac89e292130f3c1b0490783120b4a47cd3f507e2327a47bcc93194a1a5447b48f5994a23d4649936d269a327434a88f7115e325247bc59d0b2a217c3118a8891eb30c41478c948403080480348f38a3a146c0248085005a194c32a817f02f603e2461c51915d22b82429d2a910a522de0998ba08c37145c28c861b215921ae68d88c31a091e9603081968e7f01dc429453d8e7e14f23a9cb8b172d1cfe28b80030a364aa41af472d99061cb423f848118fd1cb667b8485190114f605780030c9216742d286530a32328c29e8427193640542058c99269a32749bf849b08fe2e3229ec53d193d057e39f815e8e3b01248e2462f83be0b822dec245063512ee1f684f28927052c245c3ab0991110628b8519185d10ee1408fde839b185c2b941b387da41d20d7c0d11fce008495f400399de1d4c0014105809216f2053c5190a3618ba001cc97014e33ac678800318ea19242ce85a50ca6146428d8147032e01cc065810518ca109c643840b06fe05e467484a518fa12145c640a799d6) (ReplayFast.packedGroup 6 0x19bc8ff4a4981ca1464347927e865b053406c832c851b0394146422f8dde2bda009c0490025070e117819f03852906071839706ba12fe5f284be947f04ec09e8dac946f08a411d841c946303541d293fe8ff30eb43fc43a9833a44a402683a90a5e401411b874127c1111613386690889289e072919e8aff1b9c417857e9447431419749cf804e008410b49c789523fac27e8fd492a71b4c50f89c7139d25364a6850312a5287e50f84f909fa271250fc9d509ea273250acb2309ea2cb2504c40902d927d66af8e4f02de37924f3c04b009a0b224f2d051032a063c065807a92131f8428645d1921217441b149e3a1ca13aa4e3c503138d27862cc85930092013c215497f92fe13e427e8ac692ff2b3c2818ac892f32b7c56a84f5159910c65378431145925ce7938dd308de3cc2290c5211315258e7188e490bea39524aec037006a00c469c4753972a1d4a49cc1590e1121f69f493eb02d91d4e3a9836d182d13467d8905502b2134c268858f10f912f60728271061612f2499c5eb068124ae4238705168523de21b922091df1a0c49c483f84e60712418d005054d201e072830b10411e7613382ea8d6f143c41886b68a031404219897e84ff09fc0b083008d33198441f45258cbe1e743e885250d3206a416a82a28bff16d421b85fe87a31ef48fc42238bba081c127831f0db2088c930880707a1181633782670c09238e03b91a891af16fc9809138919313f47cb8fd2911f17842ee8a8087c3035c11983e09117035411780eba7b203aa42bc0310186425a3ffc0431ec20e3489e4005826e0e342418004897f04dc25f90e700d51fd633d84f90dad1e6623081268eaf16642d083e527b24ef23aac24f143d1c261b384f922d918ae08181708b1318ac31985888aff1adc35a857f0c561c22058c4f906ce1b6c840905923e1002613782a2800f07743aa87230162001c004875683ef07dc151436789f2211c8fe8b7306ce2a223c7c39f08321e621b3c4f9108e0d9c42384f90db618cc8408587099e42143f085d91fca1e3c369850d0a1e0cbc198813d072e10b4063824d03d2215c7d78557108e2dcc8fe87f5148e222c4478a7b1bb61ed22ddc1590ffd0bb631c82ec86cf47f454185e10b75088e10385dd049e0d9c111488d911a4bcc44684f711834a1c518443988723892451c1ef28e9228635385e70b8e16b244fc4090a5911262249360912f3f1c16245719df61b0c77241d383a615c459248918d1e17bca3d8890911b13e427a8a870d1e22342f7947b14b62246832837b025e07542dc88330949223627b84f91471221e1df8344910b00c401a8037006636f469183f11b75220e2d992191fd521f631c82f0842b0594016401380260852105c013041521e600988c080af004c02b483d802620f23c1c0130f05066e009819a90eb004c59b48738026505a296c0130a5921c60098fd890df004c471486d8026525a434c01329191d8e009876290cb004ca06486180263f8a38bc0130e2d1e1600987848ea3004c3a8479b80261e6a1b9c01306e5216e00988d690b3004c96b485380263f3a427c0132395212e00992349067004c88d482380264472406c01310191d7600990688e83004c8264721802620ca016c013005901ee009807a844b087411246b385ea0c520bac6a902e9162687584d08b07160c2c48bd30d651bf62f681d68d7304d408b469f879e1a7a2fcc0e50bf100ee1cb803a844300d4110468588fa3fca33cc651048119d628e8720844b076c1124379877a0de2336c66f24190e261c48852835b1bbc0d6465b88c62572316c27b2945183e07291a68547039415142a981ca0aa2152c0e5054917e613793908b9b0394973458b8d46162a2e2cbe516e116be33187408acb19d4a15405d806e01722a9c51d1265135614d8f8c801704cc06f848500164dea01dc509007511163418444898b19bc90b44ab87a63a2223dc483069d11ce70884071c290f6602780491d2a35f42038e90854f03941534349802614b4838432d8026409a192cd451aca1a546ae400b8e4a1e8c059800b06d503ce0f180f285cf052c5a242bb80e601c42bd42658592477c1664249806600c46904241829623da104c437227213d484287e115d503fe012802902d901b62eb8211014a0912035c137023101a623d862d08e5019e3bf90b520b220ec26a803f8b021ada01ec06f290a11aa01dc13b0902001487388128073164c2d182488027019c07f806904de0f6416a888d0026220c88288350fa2453c4428209007201ac036857d0df6154a009c0ff0482004c4378069007a00fc95c91a50b5e171432d834900764f12120c20900d200f401f8241110642bc95c424181fe01a4446826f07b20b54104831d220a20d43e8914f0ec2221201dc069105e20ec7eb870705d60cb413282d507b1004e009889704820c94034868b01ca00ec01e8fc90612131432d424180d2039401d803d1f920c2413883d905aa03fc42c87f110761c1c19940ff80722242034c06910e203fc2ab860f00ce221c4418563111903fe0338069095621b401c8891110e21cc43886690bbe19e442c8869062a1592034c4ab10e608249798067110e10c42ef888500722244411888c80cf004c93788968073019c035803904c2171c2fc82090576349c3664039807201a443282bb0bf23b9a034c2bb0412)) (q (ReplayFast.packedGroup 6 0x9d627683fc81731a442528657030e063203ac0b904ea1b0c03a86490ca6147428d831909da1dac4384319817209d436180750b4a3e84276427580ea09d44358c6f194d09d603a85f31b3615dc9aa424997c628b203ac075029e3fbc12441e79bb2354c0b78e42805f00bc6e2414583ce13ca03ac5f304920ebc7f780750af61a340a28061229a02e41b0831909e613ac35386c70d92118426d81670cd6129460b82750a8a2efc29c43198be609241d78fef00ea15ec346814502a245349f280b906c2173c18c86a70d8e24bc09084350b9e10240b682f91fee19da21ac68d16de15142a38c08863313b40b4831887eb165c2d483fa8633173c34684ed17aa1aac1e0816302ce15143b185ad0aa6083418c436186c2092405c85f3086a0ebc9f28fef10ee01d40a292eb07ea0f942bd84ed0d4e25942f78b26886b04bc12483af272e3fbc0a881310be611f47358db51ce634d46ff881303d2010c43c8737079e215c47184351d2d08866d38e091c1e38047018391044130262528657030d21e623e8e6b1a6a030c6da8d351c4e21e46ff424998120d842f980b907564f9422b83e7099605142a59397256a11f41248dfe90ef49c443b84ea92c705bc4b14c0986c24f948868bac86c302e42f9836097ab129423084ec83cf4bac27641dd83ce07b40ee82ab1d5521de054808b1f41092612480431a6a36d47538e6b1d1604cc40981eb018621da43cc81321b246fa351c52d0599178e0c1887883e307c413045b58d46178a00bc095002d11262f58448844716d411141db83b648fa58dc08f1ff929fe09992c49143034453f47ab83d22c6a3abc5a90ead1de628c88a08cf30efc3bc42938bd60a4a32dc64b0cf10f161e2865a8cc319843d54b2b97aa3d024b2d3d912c902e605c8c091656032c9584b2b817205447f784cb07562caa604c0b918124f949584c09983e02e40a885f31fde30245da4c1f817205440f94c1d825e387220ad2bd0462105260dd29b031902e605c8c1b1d46053c7f78bb4983702e46378ea2817324ec05c4c17a2fa5004252447581b2115205cc0b920f20ca423a42859bd20a1478c4c15a7ca49c205cc0b927ca370a44bcd611bce367c44b8e1c94fb35ec6d98dfb1a66225e44b8812817330540468185031211d434493c70ec229f405c4be18d4e0c345f04c15927617cc604d4ad0df1301e2d2859d084d2f865f0816c85ef1ab417b820b0cb12f8e5f184ff09f228aa5f1ca6909ee28e25efce6b1afe02fc5f149dd949613f451d4285850a3b024b2cbdf1fcd256e7bc8f8b1dfd254e4a98a1f13b925466fd8d7b000e39724a6c24f1309252e4a5896512b625424a5c94d12b6252a255c4ab1a6530161e483508bf740e42fd4bf99ace347c0b78d70905b008c0d1882c94ff4da495f481797f23d6a3fdca7f102e1fea600c317062a08f415349998182031c6c346298c520c52375c9990dd619348f74bfd83ca077c75445378b6614da570c77115c12fe62068d9497df39446f3816f1ac12f8e7358d7f1bfe001c72f4be192e2048219ec33d08d52f7e2eb82310b592f660b78d4e97af388470385f51c2d2f562fa8f4c97a7175c1068244979f34fc6b285f51ab103e632680f8979b37146f585f51bbd2efe11f9164976b3ddc77e85f51f112ece11c93fa976337746ab816f1c8d2eb67f68e6a9757195c1674ba18786025a5cfd077062d2e763b08b38972f16542d283f690db16542d283fe85430a84152483fa68609fc43642a1907e0a825cac26f05492e36354832712b12e2e106878296ff08343904b7b8be61bea5bcc273054d08ee11d90fa96572cac7494b77921e10dc48c4b7382a24de42644b718f164bba5b7c12105ea22fa102c20524712d9e2cc91b08f17164c3c5423f845a08fa110c28504411cc613782a68e531cc43944b49849e26325a3c59928c52ce61948b38964b0ebc84a4af1806600dc0188d2483430b040d08b2495432bc46d281351b59054e2f9815308662a824bbd29f12ed2b9e57380c7018634c259fc033006a00c46914b03960607940f68ebc96731a2c1324b37a50e4a22595ce670bea3a82585c04316152c9628e8658963707940f68eae961701140208d6a96073acc0f38f1495f7031469a4af1827204cc6f94aeb81762b7c024807a95d3013403d438f95d23dec1c78f5e95d30e641c58f6a95cf34b40628e6295c335cc05e8d2c95bf2b7c06280c11a392b7e69880bd1aed2b760e282a695b30124064807a95a3093c4c3427584e609d43cd8763068928761278980886317cc98e84311439148610e85208ee302fc0618d1c808f011c3b842cb8d1609bc165497f8b923c8a4adc4fd09ea256a4bcc97f12f12b3e409921105151cc63988ae2913348ec5678d1680b3016444c4acf8d562b2635384ec8c8f19443238141029e127a55fc5950b4a0fea393c40700a21c9c1c44ab38a123dfa0eecab3157e07ac0ee8ec8957f2acc76181e11da52ace0ef81ed03d23b1a436d1bb005909de13b886c954f11743844a87951210dc2198b468eef1ddc6d7400b881a002a542c38b080a002a53fc7fb081610146c94a7d80e20992539c1e503d23ac2017c02f1a7d1f4e27b84af0fa63b5a4a5c4f9129529be1d2845689af05b426b802c94cf24ac4de4a6182aa13824c1c24f13050f562da87df0f5a0f545f785f68cdf) (ReplayFast.packedGroup 6 0x28623e9c5dd063e099c46484ff0fa613840aa8b53104b040c51d47d3889e1f4c5c081031049232618f9223190229843e947ed8df21372302c4e702061ec454a44ad8c0a12b454e86a5953e2b1461b89790fda2b52302c4ad09fa2a644eb44ad895a27ec37c84ad09ba285460f84c11a1a1a944668cac895b1be426e88c90df21374256860491973fd48d591748c0b13f446544ad8df2137418f868309fa1b6c4208fb10d0e181425689a711ee26fa3eec4f502b213449ab87e30fba143c3a2842d02e60264a144a9d949629a427a83d0953313f4238c47107a22802238c471063e181451e4a959b6610446eb4a1596762bf421b86351631233621b8a4b0c6b1314254863491970f4457988f7162512b627e86830432099c18f875b0c0a1e1c3f08331065e07a416c850f0a1a031c25688cb086e285a465c8cd1196094a4ebc68313ae2a6454a845f09522426373890893af11c418f91991579232627e89d709524664286831f0fc2232454e49d7958223dc55149c5942a2c641e8c4c509520f4247bc4fd11ee3faa499c9c5013a2d6a412cddd26ea3a4a40fd4bf1ee51f4e3e98b41086e2e3a3e9c43316bd1eee0b78e4c8a1710b428547b1a6e204442348fc28eff12a45bf451388661f4a247c8610ea50bc6430836c840f144c133820705e21dfc85a8743107605cc247809d16c5144e57a8b21013a144a3b3c4af12511a5e5be8c2b11ae3142331c7b112e2139c5c545ef8bde29643b389f1236e20d43e88a570cf630bc34b45ef888624cc05b84c10f6213f43318abb1a122f5457285ef193208c4798466389fa1a0c1498365088624cc05b87b113ae12bc33186971a12209440f8ae50ffa1eec2f7880f098a290a4ebca8f236e20d452387bd0989082e22187b10bd6083c831820b157e08e44eb480389f2483a389ca570cc619ec4018a588d4b1a945be871316b132b63528a890e262f9a5e4c7f317910dce0b48372935320d43de84c51795162e4d489d48b13284c5498a6913f62a3496c815908be13d42c482670cd2162a351c0ff13ce05b409486a290e3012402786308bdf175c0b38163078e1aac2f78ff7041a1e0c43884d906ee135c1f38420994b20bc842904102aa4d5a4d6d289194919ae3358efe8eab1d544d64cab84be187a652c18f1fbe320a651c94d14a92b465688a6295db05a427040ab8bd64af488580aa935302745b5487380560e023b3c65d0cd22b2a247c48f1f6a26a2315c20f208205545e087670fba1d14315482b82d221ca413c02115d91f6e3e0882726b9174607f93128aa311b454445158a2a15422d4c5eb0dbe4fd42d4457f90e21c82238c31f0fb50cee19d85d085db1a0c281845f0afd019e0ac8471063e019c415901d05d91e7e3cf902d24111c4e133871299374dd46e94c6598ca40da389c1030e2532663b28fcb05250bb617693da9733374c3618de890232e64408903c992f358c6af86c31a9932461918860991f0c2c2fe486182d241444304c8d9e6a38342408f3c97a317248858cdf05251dde0008bd087c70c543bb40ad815a3f9c16892c307c6172404583f6990f09940eb901f190b09bc16943dd87ba1a82641c97b0d861dda640c31f269e4202159c191056606320dcc315062e09cc0dc82a698ff194c324860a98fb3a7c3618e7c90b71d4c79e42cda76a0b32305c65510b6182a63dc75310f131d63a98f368b5316a42134c719dc20cac78247ab9a82371c0b78e3283bb1eac0ee8eb503c63b4a632c5b324312cae5958ee892c72f344b18bce98bf2e042598b9083bb07ac0ee4abf80060d1c55f4c599dba3c6c1958f0098ab07e41644b7f970a12bc5c04b4d96fe2d32629cb15095e2c3a5a6cb4d09662d8255dcabb096612a45654abb957612bc5614c4198823a72455c19f1155313e1d28cc4989b41741554c4b8b3216843114c49a2c2400c9d94c478c3a4802622c78b1b19310e2cd85a30c45310675285091d2d2dfe25784a916a92b9635583c716fe2b9261ec71705490b4606a82d120e930ee2e28bc685a346241684c239c4a3a646fd8c231d1e3a240718389256e01aa61cc5d3294d30de56284a9159930ce072927e98232fb42548c10985f30bc25984a914ad30be52384af147506960ab8217034a0a8a612d2d1010e4b32611cdfb1d1e120c74c485d88ba0b6c42e4bafa0fa06d45d7463784ce18da610c40f1786307e25784a917d52e2e35583c717162b9260bce991d3e14247494c13889a112c03d4c0980ee304a5eac6ab21152efe0dc835696df1bd47c346a18c0e1a82572c5cb20d5227e9b59202912f16642d0862481574af405590750116109a200c4ff232e26f21fac3f5080225622f6d2ef025e17b459c475d8eba112243cce531ac605bc6f448779bae39040b78d5087fb0ff430385ac8b1b19ec18f82670b1a3e723c8c15121451a8630885ac8cd73d2c1958f188c6317ac21545bf9cce030c69945979082420212bc049009e108a12ac31704aa095c03d42cd913e0b322bbc5bf085e1ada2a9c19305ea06322a8c6a10d024554854403f88e20c7c27c80b10aa221042678703007d14d62e485348a8f0dd414945399f2e1e4221ac42f2445101e37387e0876b134418f884101610ebe2f285c3040e2b941da90b50c6244aa03ac0750be648049c284ca86c3367c7b38f77080e225a18cc5a10b26))) (q (q (ReplayFast.packedGroup 6 0x20bc7eb8f970cd22ccc1058af5133a15dc7c9837302aa2db2105c03d0d3601a418d80a302ee46dc41c87050a1e10b44178f970d061b5c2ec820b16da0d040bd8e7c841700f434d8069014605dc34191b7105e3e5c81f88350fa23fd47eb8b33161105de0bb84fd174a272c5b68155040d05de0bb8b631642272c18f8207075e05545b68b9282ef1a0c1e88b1704ce0c7c3ad86db0f0e1f844208331065e14342878fb10d0e031c16c82d7072e26bc431886711ee094a051c69b014613e427e8a4d007a1a6c05184fd00d20c6c0bb887b105505de01e869b014613f427f80690636082c8db8835105e20e43de8fd70e8609d40bb8b0f0d0e26ea0bbc6ab020605c40bb81550132496c32184590c96194ca2f866f1baa0d1c3b286f684eb2c0434389b28417028c01e869b09fa2c843028c0c833741ec81481550b3616ac0b9809904e9043e2768c74814700f437a803d00d20c6c79e40698d36066c256819b00d200f42778b6e80d3066c34d84ad033601a401e869b0146082c087820f2082055414291b7105e42143f48a4c850b2fd43158b92821f082c1e8810e8417082c37a9108821f083c820810f05da46dc163882e821f05545548bc8814700f42eb83cf033601a410786ad0dee043c0518ff714b246dc4178f972152294a087c03d0d36175c1e7819b00d2083c35686831196043c7fb888f0dae210438191b7111e083c82081550fe630a2087c03d0dee066c03480a3841e216c7529041043205840bd8179021e368470f8de915c61ccc38c80a31ac608f440a828483375294034c03d062a01a40cd828989de29b20cdc03d062a1bd4034885b19ca339c740819b17fe1e5488481972562089c0a39102833700f434d86f5062a0bc436e8a4d09f21c4a034c289033600f434d86f500d23bbc2ab85ee85e313f479e4289833600f418a869b09e60a241e38b6d10e230945c5428989e60c5414482f11cf6040ca45428989fa0f44144903f10821c0c8db88c916ad0dce5c98b01236e0c7c41785831fae1e72178cb81161e2f0427f85e504ce0c7c33489570b2d0a2657f8445170d066e01e869b062a1bdc79e84fd1d024dd44128dd480d300f418a869b1d024dd46ea81031e7a13fc27e8b80807b1a6c3538373007a050c0348289159a066c56a897915de45d43f287e30f7a1f1c82a924d22721fdc76b8365155e0ecc55c84430f2a109410792bd0eca2b1491b87be851300f452d819b007a308453484f50a1a0f443f28beb0fa23e7a0cdc069007a0dcc2e386a702d2066c144907b0d861304610832305e23e02144c06902d200f432282890aa1163602f87a48aa330842608e4b1d32484c9ba8d5b09a305bc6f04289851201a2207d423202101a601e89fb081e00f42688b2316ca303c16d8c211786040c336876d0e0a1d0c3e0851102ee0f4c03444d1807a134458c8b3d098a0b6c3ed44d1949613143e1876f292619b2207c03d081e1a9401e8a5b007a103c54e447189ea29a2207c03d06e6139c2078acd15de14c425783110cc62ae427d902a881f139c01e8a4b0206103c26087b11bc10bbe2608e78807b00f44f8803d09a20dcc1778471080f25e434189f313f2117c203917488e3171c353819b08e22a945658a67156111c623884af080227b2268c2ef007a0dcc14489f112f22aec28687e50fc23e5c85489ef13f21fbc4fb448f95763fe2177c03d13e20bbc34184fd0db6211c382919922ea2b0a238caad11922ada177c31f13d500f61b982ef08e200f424784ad89f213f4526448f86e60bbc238803d09a20dcc17784710aa200f62e386a7033600f4191848e807b1a9c2e3819b007a28a450c8a6714ad066e1e392e10bd621844388653033616b201ec68307a2232c01e8b8511922d5201ed2e111a600f2238c47109fa280c3028a5688e312b4238858c8c0b19ec16d8267063e1d6c86944ad85de0dcc25686051476040c3e98311193639f23e9c3c710e225c45ea8b8b041a084439093711731181630282db0fa6299c51448c9925640fa42ecb4d013a4a923e9caf516820c7c7cc89bc8c0b2d8458f8b91086b0c7c2f2843485df0bbc30284f909fa0a24526460585de0a2426882ef05121542163c2c7145515461e88a3d0d06117c37387e10aa10bbe30284fd09f20bbc5264605895a0bbc2c6ca4d076a280a177c4e709821ec451d860505de0c7c58f44ad87a22804617858d148d0dce25689fb095a296c2568373153912b625689f106e612b44bc86830fa62b4c22f86e70fc214342548ac08fa70dcc25689791fd6211c382850d095215468ba8a46895b12b41b984d1949a28ec42e8a56895b13f41e88a450d063fac42187d11fea13f41e88a4686e73244256403d86e6119c234803c895b12b452d8551095a134436ecb1d17e21e041da44d18aa212b42ee87d3152e25e456384d110821b723e9c4ad0fa6280a3f6c6f91fc114e6219850f0fc61f8482a85388fa717742a884ad04ce293427c8159190115462568a5b095a27c42568a030fda12b43e9855117791f4e2ee831f1192488c27f82670d4e1f4c46689a7078e28ec0818b5302aa1394321864b0ca6517c6ef88e31b69269e2278b811d2e040c9ba8dde919b099c35386bd0d8623341e38a3b02062d4c0aa84e50c96194ca2f8dcd1b5e238e471800e919b113c5c08e7702064dd46e648c9886e) (ReplayFast.packedGroup 6 0x47c09585510a6a00f497581130556113400a92b1007a040c0a286c30f560b5c5f1828905b629c2155c5c90c4617bc2f381d7005606740a2903306bd044e08f85c901a20fb431185e709da075c361831a822300f408185510256044408985c90dea1a9c49786c30d7a0aac303869100de0fd217ec2fd10450aae4978c4b188617bc6228779269240cc03780ff1f7a51e41af41138b920fb462186230bce1bd41f8892f0d8644ec15593ef00e2075c0378fbc8223044c01e81111fbe320c0a24111822604ac01e811102890b7629a85c907ce0b7480a4111809a1a9c35e8c83243a0444014802108ca343c41e4113807a04bc1f68112825700f4097812a8633320c1f1412b8aa200f4a1385350632112c0958c6f084904ae2a88319007a509c29a812b0aa2112c30385c9020600f437a86a7125e1af4348806f166225648d9915111c904ae2a8831908960fb401e94270a6a040c37a8c8302224874014812a8633154401e94270a6a0c642cf86358a6a17bc80a849d029e18d22cfd2a9252a10963488b308633154401e9427022614d418c85ef202a12749f291510cee062405c43198aa200f408985c90c460c6449786bd00de16742cf84248633040c37a41138aa217243118535007a4bac0c692890226320c18c41138222209c08946358b92188c2f785e7168a19ca132c69104c9066e73c819b1cf918ae24e849f0d1a0dfa302c69100de25622f7c5c918960fea2f6ce790d2a39b22f2cb491511165e07189d88b1300b44198a5e8b0b1274027884a81f30dd405b841d041a03e22c1c63d0c86127a12ecd4b04ba38ea2bbc88f20ce1a042c2456b87a200f2095c12b2985154608186f88a631afc5f08310880b205c202840b1b21054e067815288e34ed4097869108e11096a26869102410e562848e6483e310940f88f71072a3d3a262cdf1102636aa247c39707223a1a212c397084904e651f813881f320cc42980f9005911c62048406888b1a441d941538832054a09cce6f027236c2212c39107323d4a0f8c39307363d420d3d0db03e2069a203cfbd109604ac0b643f5992a25621efc997132a13e44c943d180de0c521d9c12f245e40ba1d7ce391a9205bc6e74373825e2c9a1a0d0e10cb20134419831b833a20b2051c97101450c1e02780ff0d4e0dfc03982f1010e10f44b8883c85e303fc1bf839f202a0fd42b58abe800f35d46fa8e5b000e3982163c55d0ac629da144c70d14e10a167ef921d093d082e0898111243a276a0cdc5091ced054e1cf8454820700f49438329025e054c081867682a70ca43b09287025e1a2403980711662407c2f64103823e1a4c2f6406989823a7201ec03d00d24a5a051c20f0baa1e2c5b385ac80d3054c051820b0d8600f4377869b00d22aec26081770336040c73741538d3600f405186ef050a238c349811f04161b0c0348329250e0bc40a981791fbe0b1c5d84285807a028c10586c30d26047c194928725de0bc40bc8141058e0a140cb420b807a028c34d80690512047c349848f05e205040c0819701ae082a178c32917390b663948a7e85af38f46e9816f1a990b1e0689289032e05040ca415382a64752144cabb05dd08ae069822b258509760b78dd080d300f494b803d0d360a2405186ef00d21b0c260817703360974081c329250e3a0c9488102833748e49bc94c482070cac733406981460a2434d819b00d200f473e853109824dc473c8daf020630ec27a84f7250e317a144c19b007a1a4c0be8179023e2e72142c0d9254d066e01e819b252d09d600a8147202218920cdc69b033600f4194928712c226b40c8419b807a0ca401e8761023e09d403492ef12c22ce42f481411fbe065c06880d9254e1b0c0cd4275807a48e49bc8329250e4abc97785e90d3625845b9869308aa05da133cdcb1c6e05bc6a242538e7e2e5a0cdd2ab2532094c0cd410f821e38fa129cc2f1e060cac78e420b81b23f7462c85091e063f0478e419b9b8234ec0b78e2c821f2f646ea40698d3600f494b803d01461bbc1058069089e066c349810f05b6295a105c03d01461bbc034844f03361a4c377810f05b62a1c31a8a46833713040bbc171085a305c3618e7d0a1239e20b8ce930d8639da087c25d2556238c08786c31e0e3c5c781410f9e263c3c2848f0a801f302400740a392c200f2034d287007b01a44fd806914b600f434d806902e2028c27a8c2d135246da051c03d0d3601a40b880a3236e20e438291750d2e00f434d8171014646dc41c87050a1e10b43a1810f033600f434d806902e2028c1e8810f0636083c5e58ca5236d043e34d806902e211c401e831502e2043c2778f36821f00f434d806902e20c541e8810f0b12172427689c50fba2f2a0b8c06914b61a6c0bb8171236e20d43de84c513b905de34d8171236e20e43829175106a1ef4262806917d505c6034803d0d36028c27d8bb711fe1aac0a18bed060e304426287c30e8a05c40aa925b0c86192ca2f8869062a36bc9558dce814701a401e869b07a22fb2034c0a300d227c2051c69b00d2101c034869b014613f44f840a3807a0f7c01e83150dea3cf2034c03d00d20c6c05181770511081e27c84fd126505de01e8069063617f4051803d00d21a6c0bb91b7105e3f5c10584ff09fa09d45b68155040e267418f9202841700f434d8069014605dc8db88390e86)) (q (ReplayFast.packedGroup 6 0xa141b9814501924fd420185d512e20f3c1de8891041618b45508e731d4609241f68279041a02d474b90e1083a16b40d381cb033a074424e877d0bb239ac1218a73110a3e9c2538075018e1d3c5448a81071e150447687b4850b022401e820b21f109ee0448e8105ea0c42133c5091e19079e5508bde83ab099c19581e6828b0c4474040eb807a0f440ea822b0a7e00f4075814484a713b479c4249831a02142c441d58ad608ac0448f091dce05140be81d4845702242b58e80828b022401e81451e7107561958f2083a722cc47480dc82a3077c0a841c3a1ca1b3436784eb0b323e820d8c509035717d47c14187817e365a0a8c13513b1034e0698ef2823731040d98ea28223190c328864b0ca6517a069ceed1b0e3bac3938e30812b166c87a4089811202541b4803d0112025409787910aa2184c30481030112025401e80d30aa1040e34885832716127c32886530c09034e0fe812f0c261864159818f244e428c9bc81490d22491480f8049093a127c59886510ca603e204ac089007a034c04a853f01d705f4222409581a6154404486130c1200f404a812f0d2201bc45c8e7b11ea0c543e686bf0a6211849cf876b1079025601e812f012a034c2a880890c26186430e8609020600f423e86f50d4e1b0c35e80eb243a2a8473681711cfe0e640f686911172061c8128479055604843e684db009e500413c93e5236616b4578858905824a4c0c98adf057a096458582190e16425c3a48737023613146f781b11bed03ae08186f50d86154404486190c3a05dc73f85ed14e1025606985510112184c30481031b121bd435389710129034e069803d025e03ac04480d70d22082c2a886190a7e160c2228183093e195c870811111c20864231861d020611f49548197035604c41f0810103a50446044803d025e154408180d70c26187430481970c8e1bd41428151022103ae069803d0d220f8c01e900f01d5034e0448551007a034c95480d70a7e047c2c6807b024a070c24e8691088a127c0c1865704b2438427583532216224c42540d38aa202243098609007a07540378319025e22e41b980951f6e2b2204ac0d30129075601e86910415074e0f88b3f17f22ec46aa8b030082030484b870f0e6e1c6c08d92f51a51061e45c860482a3094c29141118d4e034c9fd89710dbd025611594028113154401e81110d220224230938b204a3eec80d900f273e1dac1d0837f079a1e0c0e9852d03aa407c0c34089807a1a440978151011202549f1814d093e195ca0e9070812b00f42a8811102a202240378691025e0ecc4f3902f029e195c13c827b023e4aa488684a50eba279407f86a3012a024c1bf8779062a0922044c1510d2600f4081855102a202240c1817d00de0b34188893b0b961a44097849d093e195c87082fd0b0a0c6c1a88c0504222e840078c4a85fb068ca5442cd807a040c2a88151025e04440d5c6f50b8e0a12044c0d1256203440c1806f0d2204bc0448311062a08c4886849f0b1a047c954865721c206ac011808b0ef2075a0d5c49d0d22212c054910b112502260688691025e4a5408f81ab032e12742c1849f0c8e195c87083410046022c044831b03ae1a842f38fae82a300f4037812f059a0bf49da818f081203fc238834902a2507217ec2cd007a01bc348812f0222154417e8fbd03120f9473d88f506220c5429885cb0d7e25c400c8021012648e49bc82d710ea216459843e580de03fc348812f289a021c00d8465080e129480f83a12472074c1bf910b24e10bf601e869102220bf41f1c20b12f50bf601e811101d715440758e7a859b00f40378691025e0bf40c780ff05990bf601e806f0d2204bc088855105fa23d418883150b961afc075820b12f6399c5508fbd031214c416b877101260914626895081d701bc18a831112e223d4348823101d602d40438530816b04bc1b9818d0f2a02d42d4431b8a9a227217ec1111cf503ae2e386a701d50a16368893b0b0509266388f1e837f09245f18a5d0a0a29d2075c60701aa03aa095c60705a1044601e8111025604bc348806f09e61a9c36186bd09d611840b1816727164094142876b0cea182c7c887630b120e840df91b327ca24ec938845115422b9c643803d025e062415e800685af14642f38604825700f409586ab08c23e842d283cb079a1a440a2876b0d7a20f20e1c461093a127c346881a825704442754113823e4aa406885670dbd04462a881110c2e04ac55f81130c021724081803d03861bd2155c03d0aa2172455f81c38d4e24bc35e86048257044c2a88111020600f430085c90d2201bc37a86a7125e1af44ac812b12e210f2095c3f10b9201cc038805f0ace4b0c0e1868d05fa2562089c03d025e044c9548551007a04442a5908902561a4424e83b30a9a060c8858b308257422401e8691245e0b3a089c5510222185c0898abf007a051435386bd1052320a089c551022200f408983f107ca18042e481450d4e1af4348804d11ba16b49ec945f034618b444e8833005a15344434113807a04bc08986bd0aa21a9c1f281110c02172401e8691025616b49ec945f0c5a06341b98049257a08342c441c3838626842bc412b986a498a089c145007904462a88103007a04ac08882ab02fa044c16b844d18de4ac422242d782f2312c62186350ef21bd2089d2952716044a155c1112552) (q (ReplayFast.packedGroup 6 0xa140a181a1039a0c1a0d0c5950a2e14642b983190b3a0d043124143813e16742ca82890286188c37d8ce482870c64068809f0ca6169c32a82f7054a4d6c9f788f2813f0c642ce8595013e25c43618143041618840d08003068e165428e811f1db2074a105c319013e1b0c0a189710caa145c28c851d0c8215cc293820b054e31fc18a41438d8625c440a81b3252a0bc204fc3190c9216740a18343013e0a7c9dd409f857a068463c8c5d02de027c645434384aa0c621a0c11f0941050e324859d0a2e165428c8641102a0a2412a86230df61b9443582f102862a2454084a70bc2346c2208fbf18fe156c60c42b38a7a329a142c2850565037631180dd19c50c6664a8ca70d86258437a43158b4e1654122859d0c921b9468c88e911d60f7a188c44309d50bde28b8519256201cc9ee42cd98de188a142c6550a2e147414281c8857b16742ca862112cd0ace1668cc284ab4aa408f856683a7195415381d2842b145c28c856104a906860d08214850b0af415242558a2e14645a8413f8a32145c9d08105180e04fc00183470c921674329851b0c824bbc1c282f70de60ec412a4279850a0acc18882790006145c0208c6718c623c463042798566000c01b87010e221c7c13c4311800600dc6858c6b00821c42183cabf0c8231fc27842fd83fa490a161c29105850bc62ce85170b2a1464312857310d625bc54442d78b4e145c2ca8245129e262a0f0c2d703da078465c42d799aa077c65e42158b4e16541228003068e145c10a41a180060d1c32486530c9e145c32081f9051e0682166c0030a2e315c657852119c50b0e2d38595186216f2160c7531a310af600183470b2a14740fc8ed8850b0a1464e42b380060e441c98cfe85570a4400b429f8bc61bb214ec4fd09fe22ea084c46f02110a2625d897103650a1609e8c9284f70a3c12242799a1233fc9878c6684cb019402f845684c329c4000874a8037006c030810c8493171c945424384e25092115d00900120b24347893e84432f946294215858623ac4c5420b8b3a1654310829d0c4907c66ae87bb1bc506ae137900903560b220f3c68b2011077606d835500f209620e8c93709d5072e9088a7e838709bc41882ca83571a3ca3a82a6834f055c5bc8216833b0f9c279419384660ee415341878efe317a0a2cd5b09a2392a093c6010c1a4f62088c6c920dd043e01180190042084443a410b951247dc3bb410387da43fa075ce5502de37aa05cc6250c4e179c2bc40b580ea1302049c691059d02267fd837e810f05e424f406d82fa41c201ec215107d005e01e8693002d00f600b915104561a9c0368087019a00f400b81fd025e1274027858301124de4851869100de4e2c4ed849f0ca602e41888629045228dc27593af16621d043bc8260810f00f400b806d0566021c353812f093a013c2c193792472428c348806f271603e490089db093e3ef4049941f0b960b5c32988751661021e00b82b3007a04bc0c980890d663a02036c03d0d2204bc24f811127160224037808700da43e40c4847080db00f400b8691025e127c9c58583011201bc05a80b90c5213ac364831108c612740c6819302aa03e47de8103063a01b40d48cfb01d6310453882890002227c58840eb87ce1f2c2994087807a03ac04380f9825e1a44037938b021503ae075803d025e1a441b9862d031a127424f871d00924af49fa86510bae03e2085cfbd0b0903d60d58f7281d700f47ef811124e502e64f18e7a816b0c547404059816e301200bc03d002e01640be893b0889016601e812f002e047c472858d255202242c8806f0d2203ac353847d016a01644488265063a060c9ba893b0946160c24f836506ea070c32b83110c521b2487084eb0396075c800819d077a442c2d68fa7110a4a642bd841706be2f4c0ee81f10f6604c405c8bcd17ae037c4ec8999030e3bca05cca8915021ddc2bb834309122f9a05ac54b27150166044801726ea00f407580590b1a4aa40378691025e24ec0878583093a111424f83110c52060c32b84eb21c20d4c449883280b304bc08f88e5255201bc34886a7252a160c24e849f1662070c32b83110c521b2411890e10eae153a00bc03d00de1a4409780eb0d4e022405a80591d023a8c18886c712e2048400b846102ce1dac33a8588802f00f40978691016a042c04480eb00b202e4751806f0d4e3a04363831112e2048400b88910d923ef40b684eb12b2023488580f523664f940eb81e681eb1a4409784a3093e105c32b83fb21c2405c62693c28173069c043806f0d2204bc7de944d0b0a03d423291b321c2049c0eb4059807a04bc34880b50216022403780eb08fa05147408ea306221b1c4b880b909ba4e2c812847927ca50046898e9715f619dc74582191ce63a045508189057a0a7c02c823317bd01665fe8059044102e601e812f0d2202d40858089028a3a8c03780eb0d4e3a04363831112e2048400b86c91ce605b42758093011a07448d993e500ea02e424683070a9e0b5c0f3c26103cd02e68d9812f00de3ef405c81d705ae150c54487fb05b62ad20e8c691093a127c178854f1755051605a8087007a1a4403780eb0112069c351814504f5069e26e8c15271505160758971016a00f4348808900de1a9ca2681211d021b1c751410b8222042c24f40b5807a02240378691025e03ac353818d0092) (ReplayFast.packedGroup 6 0x4c4203ec90d02b6245c1a08925063e24647cb8fd720ce2ccc48e84fd09fe24543cc89108023056c48b890d0682249418f891925ee2144426815d0502098448a868309fa1b6c421884110921ef43e38fb10e0e088c48784e70782174c1f792f905d618e4134826b1446244c83e8fdb095206d408b84770e6e0d1c19b83f707fe004406a807d1fcd088e1a089251232056c48b815d04c22454341890d063e13f436d88430f7a09bc97b8223061e244c22d914107ae246a111c341124a24640ad891702ba098448a8683121a0c7c27e86db108e1c144208fb110861f1c48092f90446170c175891f133e18e44888921095e121c1b2850b0f2505761a083851249056e4868341124a0c7c0ad891906822494553891282b70dcc1cc890d0682249418f891906ce41640ad845d1225056e48a890d025e05740ad8341124a246427c92f710a2213448994b1099e24441dd88911c3e247408e85150e6609a437f4373921a0d04492831f12320d9c3e487c109f24bdc22f86830db6210431b837312250e664868341124a0c7c48c83670f921f0482c803f124613e497b83991222244c553845d02b6057405884cf1082163c1dd8fb10f3a0ea448a868306e50ea61a08925121a4bdc428884d08fa04bc448891d0a2a09a40088737023a386c3618e0a87330d044928919121a0c7c1b3905907310d0640092970752248c49086ef123e24641a08917218e244a1d4c341122e246497b86b5105e42149438911073352c4489434192320d04491891323c620e43828399250e4bbc48885e9123e10cc28843999232129c9c5838f871e24521a0d2970dde0d0448a8261125e0e64490890b05b6247c5bb915127ca4f242a4439986824e2c48a4341a52e1bbc23e892106524a1c3b0834112390e3e2548912870b244c485890d08da24821b9c4f5175d0da62188b050eaa10bc519435f84de089a1abc0290ac90d5689d82a0858f0b1c2ac8a810ac62a0a163ca7b058e29e21a9c3e907b604da1a4c45928ed0d0e04687ce8683247c48a89110852244a18cc6670cca2f6a0e8c4d91491000600081d0821f000408743158002180a093c001024d0c1e00083dc85fb0004302412b800204aa056c00101590bde0008ae485e300045df42d180020b4216bc0010d410b360008bd48587000461942c180020ff215fc00108290af60008964856b0004a01423b800208ea102c00104090ace0008b8c847f000411f42af80022562146c00105190ab600083a8853f000445f42898002222a11bc001046d0a1600082ae82eb00040ba42798002196a130c001126d0906000824084ab000436f422780020d5a10ac0011f21082e000887483ff00043e641f580020ad20f5c0011d9d078600087948243000409041d3800210720e6c001055907260008614834300049a5414380024b3a09fc001201904de00085ac825b000432c411380de2502082c12d0b0903762cd85a30c3d029e012802b07961c8201ed343007901661e380590e41027e00082be811313f486f408790aa312202ec1350c5d01062738c38805b0f6c627400d844e22aa001c1370ffd000609f8003000216742ca802d1a22003429f82cd027e14fc37d813f0a2e14744b8811f252a07140a1402d83ea000e000813f00060d1c0208b97010e00540008d1100060d1c4368b97079e341c09f85a50b2a146428d8c77005a11bc09d897f011233e4006861d00ba217c461408780060d1c00081048083000409f8003010e344402088a118b606841e980151a0101060008d110006341c1c9813f006e31dc016846f0276027c0208c5b07a6340406c800d0c3a4ac4664863f19a6030c468894723f605bc23e8c89014e05e4396404180023444683800318ee11bc04f813b005a146428b8261072604fc01b921301a222049fa8971214e31a402080dd001a18749588cc91186334c0f58be9178e235c8fd40dd800216742ca862317663382043c001027e25b4043939b18ed021e000811318b6000c04383d301ba3402043c0011a0e000c237811318b604fc3248653169e24d45a6816f010e3222089c5190a2e15cc327813f0b3a044a0d0c001027e4dd400183470a2e3384189829b19a61f545ba41438002000c1a387d505ad04fe0008c9e80bb0004001821500ba18740f58cc8820b2e5c06ec1cd1a29027e28b851912d500b628c85170ae600040018d071a2231dc2378214801b3454000c3190002017c9588da28003027c006939d192a027c006939d013e00049b182b28003027c00682fd028603742ce937f14e225bc36186f5173e027c00682fd0286147428c80dd26fe29c44b786c31f1e078400088af0b4a194c28d823909da13940748105117200b456f813f00fa11f413c414381ba027c324859d0b4a194c28b85190c824e8430d81ff0dca0e8c24d842118fe0b0204fc00d0286005404f81c90b2a190436681a10b3a188c97e41c9801a050c06e809f0d860054178811f2485068612a8143813e329c3618c9481bb0034324865309824e5c1d0929b0949027e00680dd002a027c18340dd992a0034653809f0a2e0b0c37a80dd0536406206ec59d013e16542d38245173d027e00686531b1e23ca006c319001a0c6404f814312e203741a1828481bb16544b8859d0caa145c28e80d103664ac415281c918e6095406e4143813e169c2ca8143048e))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c496435f869e17cc36986f90432093c0098575214a4044739835b85b60d6a1a7c5f30da61be41af89c115ee0d3a1afc5dd06be2c5418f86d90f0e50ca1afc5d326760d3a1adc017124d0d3e00b8946866f005c482432d802e252a17ac5fd09d50bae37c8af685af0edc21b83d48577025413282e881cf2b44048400b8016039a057c00b015d0a760058372814f002c05340598016016201ec00b007909de0058c3c84cb002c1964257801615fa129c00b1825082e00590dc8403002c26b4171801608020a7c00b0f0504b600586e881c3002c13b40a98016219203dc00b0e2d0196005875080c7002c3cd406180161eca02fc00b109d013e0058832809b002c406404b80161d02024c00b0e41007e005807a80372dec00cd2f311824a1c2f9801904b6287400d8a350aba15c200dc8c1250e006450e85f304b60aec3fc85f3003a006c36180b5182e1a6a00ec11f255215ea00dc01704de1a2c19485f305761aa4113869b0bf22c949588e69072a398a00cc0170be61aa418780190ae60704345835e80334a1c977801704de22942f98019146a28b45178f3b0cfa16c42928e7f10164a64528878b0a124a5479940198aae2294163400b803e002c12b887a8017012402780190846002c4628049009e0064211825700361ee412b8049009e0064211801c8017002c02f88fb0d360134025405f84ae006402780490a0e017c34d806109860d3a030c257001604b202fc5070097095c03080650d361324025401d8b1a0072025c019009e0124025843304160d9a026c049009e006421182570036237c27d88c4803f004402680168033017c00c8061032e4ed200cc42d0016018402f806300ca0e1c22a826501c2006443e82f5003e1bdc129401f80be018c005826500ca11541c38061002210b400c887d13c2038400b86f92675006600580e10022005c07282570d62002c444869b11360064463888311a900664e3887a80171634005805f00c2018c19b8065003221f435780490096154c2768e7a8033006402780490bd60f1c215401d809e012c7488dfd1d360f645fb401980320cdc0aa800b009e012c12b84c300363a6c2718e911bfa120c0b488a680370a7434d4019a4de226a005c895071200742c6825709861a6c00f806509ce0d6c00d801900be02a4030804f0092012c031814f031a35e426d887108a22bac6208c7d02e2123c6d88df900163a3212bc061009e012c03284cb093900761c48011002e0984008801701ca16342e3801907de1b2c1c482eb0d4e018400e806509921a6c60b8257042e0b5a1c4c05f00c2018c175806510fa0e1e2c68337809601240c642f78bd204da175c58d06464ed2162c30d06090a2e2ee85fa84af017c03283c70782114212acf810de23da2026c04d00961a2c1948c84841711ec7ae414f829e234c25788c6829f2f9425488da825b236425488ce823b177c5b4411189ee423a087c4051031020e12d93cf002500a600f8025005200ac10b8082821328240c741038a123be2073c0e50f3604b2070c049009e095c3f5826481ab179404840d38b9e404a057c5cb0d56043c17b40a189f21f6442289d1099d024612d801281071a9c2e3820a80ff0c7ca194057834241b2029c0cf0f1e054c20c85c9012101461f384ea802739ac0098efe8077005c008402f87460c6c2a688728027020c70380e7005e3bdc0a7803b1c62038c0288d870092032c009805700f63bcc77683a7090a3bac14b87970e760472028c02f1dee020c703805108fa121477683a125450146057803b005e3bdc02883ab074e0e8406940518106381c01d8e31005e3bdc0a780e700a201ec63780bb1de6102c92087230e6a204c02940518076020c7038e3101c6013c02f8eed081a014439b810925623b52028c7250f460b1402883891a7e3bcc06a8eea807709540bd8d8700763bcc2058999005e3bdc0418e0701ce04cc06f8a851dda013c1d0872f1a7e10fc162403b82fa00bc77b814f0106381c07380d90756015c574807b1dda1214946887a805f020c7038481005e38c40bd817d1b0e03840a3814d1b8a204c01d87330e6e3bcc38c872500fe040c69f407f81ce01fc05e82c5080630241e780a10356005a070c02f1c624aec070402f8106381c240815f1de6020c70380e300d61ccc39580d902aa129c0cb92b12552005476a802f1b8a0a2c45b93471dfa3b9c7a182811d620f9c5378d99181217ac088862082bf12042848a4081c305ec6c380831c0e120425380e71b8a037c01d8ef301b2038403d82eb10f5042604186b91c0d039e08f8e6a81ab28c49a885eb01a9014e9cb8dc4805f3334029802e81c337141c383ab074a0e7c77b8eeb1e863bb409d8337081a11fc1b587a10e56041c0da8108810705fc6c38141032e02cc6e281791c62038477f80d101b234fc0178ef301061b542668efd079e13aa059c0e7257d020e0bf8d871332020c205815f0165011e0f6804684ab4aec6e240d5999a03541f58254820701dc66680539dfa014c0d992b502060e162e5810e86cf11cc6b642f382b224e41b386330c724164269858f0b0e0bca1b9c0e510de213c111c31d04450d1e30e825a8397072c40942eb8096444a135ce6104b6349c124426989fe14e2111c155154d06d6140801682bb13e41da411788ba01f627c890880230044491807d105e) (ReplayFast.packedGroup 6 0x16c0a68e3517ca0cac170805d1c5e07947158e29046609b202dc0fb0132065c4bd40559a7a35441958d428067278c276402d9d0200cc02a8d8b017e3b9c05e8d4f01823cbc05d8209016638340768dd5191a3ce40d98235077200b488181ca80ab00cc02a80bb04123cd40598e0d01da016c0bd808527ea38fc79e8c8d1e720fb4a088f2f166a14241ae405b806608240598e0d01da37540998d4f018a3cbc646817b1c7e2f640408f39159e1cf459a84cd00a100ce0fd82091e6a00cc0948f2e806700cc10480b31c1a03b46ea8c8d1d023ce406c802d159e06d40e5403384123cd40fd8f3d0a123cbc0678e810166323470680ed1baa037c0998033008601ac39987370e56016c84b81d91e522cd496381b5020d07661d281d903be053400f41fb816607ec1048c8c83f7082479a80b31c1a03b46ea80df00b625a402d82091e6a02cc70680ed1baa037c25f405b84123cd40598e0d01da375406f813300b60e5c1c9839b03f63cbc7948f3f1d02099478481190e721ccc3ba872b0486440c53f84b705c1090e97883e71e71082610480b31c1a03b46ea88e7074e0e847958ae31e523cbc0598e0d0e6e1e8c14b8f3c841331bc74040ed9d0203b400a8f2e81db03b42608f3504123cf2094c5091e7903b67408ce7257e03b40f3937481673a040bc8e3f02523cd479e80b31baa3ce41048f2f00222f6400b83ed036603948f684f2805b2cd401683a507ce29bc22894010c610826284869a825304a40bc8209257e3752104d2951c7e2f640084091843202420efcf0903ca077c75c404b809652220efcf0919ce077c0f481ed1d963b9c79f836f055907ee1c683931e560ce4794418183f614bc6b741658d864a5a0adc97502f2060434e411384e20a7201ec27f007902c622185eb0b9232ac88440a1a5a6065a02fc05f148a044c050830b01ca28f42e386d102b605540b084eb01620c748c5934300de1734054856d1476201452140b18142039418585c70da2056c2758113147a0c8c34d80e5061602c442287fd02aa1c2422c88ef02c209c4353918b268600f42e680a90cf2155c2b683650636203c02b8bba82b7090c050411381420c2c07281130492292a089c113210a1f84050830b00be28f45f38327250e1a6c8058b830d8a13dc8fb850c822728f402f80a106160394037907b02aa1a6c9ab8bc304922ef2050ca3d0142044c00b8927128e01bc34d867b12823e7c22f86e71039044e0508a3d0a06005c08940a182ca017c8a480171289017e02f830d250a0d7c02fc05f014204741e78a4e8143005c0ad8a3c80ff3a7c8418e7c80bf08240b28209147a017c16b807f01421a6a16bc017128502862ee83b705ae0282145c4391c4d082602f82091479090e1858242841317cc104898b17ba01fc5ed867b049e16dc34d84f9086e0a2a104c30b0fd9017e02f869a82cb005c4a4405f82ca17cc02f81758df2020a02fc11d147a017c4e0820900de26ea02fc24f148e158c2d789ef01ca0c2c138811d076e08242ff8a3b10121a240ba805f20aa0d220b2c5dd0b62291c33d865f0ac6260c98c89df10160d6c18582710a4902a60b280a90b9909ae5038a0f04d60b6c5018a13140213f490791750bba17843f28a0d0fde282a135c9610076039416f8a07141e0b6c50184af065e27f44aa863b0dde0c3c506826b12f90cbe50782db0982281c50184af250e1a2c4ff909d0d3d0b7e50282db1406281c27a845f141e12bc33f850d00fa1f8c509905502220dca16dca0705b6284c16f8a110ade2834500832f002e283c16f8a1105b6284c19784b304d625f457b801b218e0e1a135c5f304320244127825b069602d449d826a865f0b6c1a08a1285b7281c19785e114160b6c44889fe865f00ec50782611402200c50242db941e281c33d82db140a114c50042db9402283c50389bd10861f4433d869905b609844f542df88fa283c1978a0d0b66281c50086bb0cc220d441787d11f2e0b7c509867b137a51ac82242df941e0cbc5068a010cc2282c35782de865f281c197839914090cbe1c78a130bd2118445e831d072a20ec383832f141e0b6c1a689ea87330e3c5098395105e421450094b106e50e569048a0e871f283c33d8389140a3f34500438988c21aac00881e7002d0e1e1308a04812317cc127809086e74a1c4ff4367871e1a6a1afc5f30df22bdc01d434f89d60fbc00b42c78be60b1a19bca3d09822fcc254881e8597013c0f341ef83de3152101c2e3037a00220f3c6910585070e2548bf283531e0461384f51815047603f811d002e06a20dbc6c31ccd047603f8a17023a06a61a08948823b06a408e83ef09ce17cc37c94710d3628f45008287036d04760d485f3023a0c2c37c907702d7168c371900a823b0cdc58c899b0b6e093c34d816b0f1a1f7c08e820282d7266c127943306660c7416a826f0596079c94d876102d6070a19bc1a90be61a6c37c8337147a139c9d285f3250e260c12d8e672552125423a8040866f17cc37c8019050f10cc76884f7216d06a62f98af7252e020a03fc5f3142e174c36985dd0d361be41a781a915ee4cec4aa8a3d0fea2124383807f02ba280203fc90500fe24b20d4c34f0be61b4c37c835f0352137451e41a98cf617cc36986f90d3617743fa88430ed21f4419b8017124e408c2ab8563128619c481991f30352)) (q (ReplayFast.packedGroup 6 0x2ac224803b09ce1e6426089cf003e496c03d864b0f8a02bc011808f01c2047c95f92b115b90386260869b031a4a6c64180da815f273c34d86a702ae085c083822703461b0c2aa805301b603c460d401f8d4e07440824007820a00ec94384e7078e1a9c57b85d5061e0bac59785eb08920e1416680af04ae13640b1801f0676001c1bb8200803f46944528ff10495001e17585eb0baa1a9c22482b5070a0c3c597833b078a08041b8826f0406030415182a5200215e400f8237257e4a6c7d7813101c22b84003410d86ce0064085410595da3eec1e386a700763ee4270814f0d36059c9cf807907de195c3258469020a171c2f58449026e13040d18107182e111c30b81c71b0a06144834107a57e4ac40d34105807601e494386f881f3096c2f280ed8df2004a051c4af1945025e69a86c31a65024e18f82de80db043414d835680cb005ca6488068073225c04a85c7014500de8e880388017226400b92a9023e002c918842306f600dc032881500c2051c15388a3012500de211837b06ea226400b92a9023e002c082887f0b420f1c1de83c925de047c9548021000204b42bc80370dea1be418783211f5d00de30f8dc9006d01969188891002e039444c84272726168c2f886f900ca03e4348814303e21ebc284887880cb047c011809703ae01b2005c42306ea039424b8125034212640bc800b00c20194076410590fe005c2c18107020a1b4401b85eb2726019408a92870de90456312827507720a9201bc6fb006d041e8858e450df200b2082c001002d03b621385a3221d038e00d8a3281c30e7c93c40df8b46164c13d8246819f09e4479404b802e012c294817d0979012e00b8271019e17f4827907f064641eca07934304fe00f601e85cd09d60d6402540db823643e2064c19f026d031e06c8315078e24c2062c261098102ce9ab88b10fad02a62da8845215101ce27e84ff1451015627d8a1880a32cb427b8b0c801b010c0068095019100360068271018a039402893ed060a29ac0708fdc80a3010c059400d84e2509413882a9018a010c07280512316402c12c800d00e64b2c45180e1098e02ca028c2fb2051010e0219029064641ec10980c702d2014473d82bb02f208aa028c04301ca00ca021c0db008639ec22182f48087010c30780db20f60d0c1919406808709c402181490d5a49dc0fa8300808742f406d8e7b0dea184430b861d0c0e09c435682a903f2010c02a85fd00a213ac0b080db1cf6185c35680a9060d014696080511db1036e13880cf81b2005495882a481930c8c80540c784e2036c0628a6a8153084c10780a8810f12b404340c583fa07da060c2e305ca007a05fcc3f169502f6201837f021d02ee78882671e3102ce620869a815b17241fd40a38d520bda04fc09f173613d45c7409f89f613dc5f8408794d2009e27a8a5a8043008401386910209020e09791b9002d0206257806880f303943658593127a039436585c707de096c0418013160a3e1c27e84f919460984568406b82f6000a031c0e5039a2e5202ec4670689016e27c82f280ab1ab4051405382ee3102023c2bd0569010e14482d0806f3e1c5598f76800b46240564003800a000c95e801702fe0fbc59b852a8007000c0c78005002e03240cb92b1006b047c0a381aa8063018c00582f1009d000e0028031002e060c0c5803725123a7c6fd8e7b01c64fd41de92bd0bae03243af823104720af415f8e5703a6399c9f98e93006a078c74780c7090a000c1c58e9913b20e9c098813515b20b8c738403783063282018c1831c490016002805d1c49001602a805d1cf60c4c002805d1ce200dc74c813d00aa016c650929b1bf6038c73d8e9f00d6120408c8e930e6e1e8c0298d330062010c747838d010e020403c83ad2706011a040c0cf2536115c22a93a50806106c611836b06a60cd4047801701ca002c09f846a80870e7c0214053a53612741cf841908fa3a6409e8ca1002e062c14d8dfb093a2cc472b80e3023214ec39c875903b6014c72e400580ba00dc74c8ca100b618f4325809f00d600147498081093a1a340a98419202a0cfc9d9408180ba0154325805b194218f404f8dfb01c639c401b8e99027a39ec74f848102321ccc38c8005079e01ac74984df1d4634cc3708081065a1d4c14d84431cae1bdc99b83ef068e399a002c05d0c96016c650863d013e37ec0718e71006e3a6409e8e9f09be01ac24081191d261cdc39d878f0f4e3a3c24e800514323a8c6998087013a1b8437b8a1f07de0cb2043c13d1d4634cc30e86170062011e75085bf008d01ae6fd815f1d3d00de02a814b03e600da021c153010e1e3a01bc05500ba3284120814b006e3a3c2488c6c806f017402a827900b63284120863d013e37ec7388037090a3a7a01bce931cf60b9c744839107f200dc09a80e3008634cc25580c51432054403a8e5d1d3e01ac9b740858d220902035c1e503d2395c26a8e6680bb017402a405b80aa016c02ec1470875016e02d8dfb2536015202dc115031d01564bd80cb17de015488681450306375c4fa869b0a12065c9588bb11c6a0cac62383f280ab016c0b7897b01962fbc8868145030627d434d8509032e4ac45d88c4700a9016e4bd80cb1a5636a40bf8ded00b644340a2405b827603ec04c897b019609740b78183002e2b8c43b89f505021ce424087750396) (ReplayFast.packedGroup 6 0x40cc1504023802229c427c807f2552057401d85c700121a9c18586c300d6008c0158c970256503c068808b0156011c0128b090bce02f2015ca7109f2004475d88a9115a00642f980090136027410f821b043a288477c89030c3240441dc853f16123e1458181311efa02a41cd8568804700ec1858a71002213e403f8009000e0a6c01580231f7a503c4fa402b80760c2c538801109f201fc0ae802b25562c7c02a8f7c80571a44538801109f200ec1478f1305363794185807f2552057414080090d4e0a340278b15127603f47be846f1eaa06048be8f85078607b40508141039e386a00cc011002e00ac8f48009000e006423e803700be27a434d92a50d06045a01bc02b23d200da00cc02b23d200244e489e90d36270401b8691003100de008800913d21a6c0ae89a28057002400389d280330c2c089400f801205d2005c25b001300440048007069d00260088009061e005a004c011001e012c00b869b001200640158c21006205741108c530952002a018c0070b8a070c51e402b80320024260869b000e021c79840198022003c00b8af725520024260869b0dde0064015801715ee1bbc0048007250e027c798402b8036100c21984751e590066008800f002e51c457b86ef25521a6c00480070216006400d8403086611d419b8501050e2c7a00cc0070b8a08841439287030d003e34d80110012001c007803b003212bc5f285c500be2c3c0ac815d1c46308400fc5d10699003e007801980120bba007c011002e2bdc34d80090982001c73e8053001e061c221810d05d5003e27d84f717e5002e34d8009000e2fcc58f947104e2303c003830d232a017c111800a8013002401d400b841e0b12004c5d50d4e002c004813704220834165400995ee0c3c1f786a70002079c09786910012013c052878b0c121be401b85f10dc6035c6c0400b8d220fbc003800f0d4e0c3c005804f0585003e1e184ea801700ac0118030801309cc17840078712001c004800f00322f9434d840100160c7c8cc8a288033003c004803b0712002c18f869b000e00641f784e7144246645c884ff0869006600780090712002c18f869b000e00642738a2123322e444d589c88033002400783890982002c18f869b000e46645c889c909fe26ac7a38f7d1d3e10445a6400f801200ec005831f0d36003c27f8fe51082211c7d8870500322d0c50b84e707de007c4e040198016002418f869b001e13fc7f288470e0a21047d8803b071200642578b431432139c1f792a5003f51f4929401980121a6c200800f80120e24005831f0d36001c5c28b8109fa47f4423870516b9002e008826b191e005a004c69b0022005c004801f023e24ec0078019007201a4020830f00164a645b84041823e001c020826306d201b603686c306961424771406d82063bd2034c00712aa2bdc131806c80731bbc1178038801f4aa4003800f08ea1bbc4aa4019803e056c00f806900321bbc01cc40f0071006600f806900820064085881e80334a5c03880188083494c24a804080e3207c9528811169901a600b830f185e3cb202ac4a918a5007e00b8055061e0394034801e80db0da40094055802e0394003805500da139c4978a9b09824a4473385e5194612bc74c406d800e113c2e386ef0bd201b40ee81ac80db001c22786ef211a192c326917b0ade302424585c7002e03940349473075a24c49568071040a15e403680db054e059c0b181bb03020802034c0070c7609242274055802e007e06280528017005c072863b01a2228444092b104ed002600b82610012086400b80e5000e1304610800b0c7639e49098f311a92027402a8b4a801730842608009002e001c005801f09ce0f044aa86f924a63a649698299097205e4014c11f256206aa00fc2191696027456b921320ea014a005cc210982002c00f86c300d21304610800b003e1b0c00b8009000e1a9c954800f00520e0c8618a4880530864909811f25521fec0c1817b02fe27940a381f0803f001c9cf8e992552003c035837d021d002e00b830b18421304004821909ce0f044aa86f924a6059c0b18e990ba61a9ca0780a1257e0b040a681a68013005c003800909ce24bc1f784c1184226e44e684fb1ef9002600b800700122d2c4d88b7d142e0c3c5f282610982286427d8f308013005c1308007002e002c61084c1003e00244dc826f1cf24aa4014942d23ae4aec053402997122ea41b187b68013001c00b84c11842002c00f80e5085e14443f387e50f5a00a46078bc3139a351c2ea8c030382435c16a8008805330842178007098213ec74d800f1edd007e361830f1f0226e427d89cc80170fbc4e189b90d0a2732003c007191e00ea003c011020a1a6c94384e7000e007c37c8029023e24ec471826300264f3c07c808919463edc0bd800a80534a1c00f86f9000e041434d803b09ce00a46208e9d036634d4130885c8053031401d401f8076098400385eb078e11242e386a7026e007c03d816303fe00ec08380070bd60f1c22485c70d4e04dc00f807b007613042e386a70bd607fc34d8029042e068c03b81a70182111c0294077a53649dc9c682c900ee06241c08d8480f7041434d803b078e1a9c7d0925b00f613043258469011e055c10b8107044e068c36180db25360a44167408f811e16e45d3839f084d007e1e385c70d4e17ac09b8007020a))) (q (q (ReplayFast.packedGroup 6 0x1401d800900024af4065817b032e4ac4886814724620a9400c800500221b0c0354001800e006c0ca8fbd0016000200fc01b001e001495480030df21a243b0893b1661002e0078005023e00ec001826f20e21a4437c86fd0dd9000600380ff0012001424a801b001e002c954803b01ca1a9c03c826f000240bc34882150ba643941e183fb25620a3c9f282af020212742a28b30803704bc007401983aa0042007c00f000a4aa49518003003e1be401080191512001434d8003023e0024131801b00da1d9c651401b800a1a6c0058003023e00241318f6f01463bc200cc00f003e000c37c80210022001434d800b023e0024131801b08660064778402180221a6c0018007013e006c27b84fb1499007e94b800f000a4aa4951869b0006001c3a98f81021600c46108269030d003e002869b0006047c0048263250e03b400186f90012001c07c800f01ce00dc651400b8006001408f800904c64aa401d88e308ea31bc00a83cf250e03b437c807907ce1a6c00f800b1f023d6408e810a803f00ec072800311c600249548475250e1be403c83e701b24ac41de85d3023e1e1400a8c6f0d4e2244918849d01a60a9c20b80c90389001634d8003000a1be400380091d4a007c27c80e6803f000c007400b800600240038953049e06a2002c00b02ca1a6c0058007000a3ef401d8079008e1b0400f80b500420024943803b01ca000c00386a71d263a7c04f86890242096c10583691ccd008600f92870006150a00fc69b00223a7c00492870006305c4bb8e67007601e40038ad109ee038a00cc0030012001c56885e51946144c50e400b8016001c002803b01ca1a9c00c8689024205b404694ac8033002c002803b000e007a005c0070076039400186f900662082002c003001600147308005036e004a002c28b000e0b7c00880030012001c0ac8ad0800747a4353800500061a6c01080190336021426040198022005c07285c700061b4400383110031008601180110012006405585eb0b8e005c07280030d9a008400280070d4e320c14f80f70126018c73a40238022002400c80ab002e03942e380030da21b340028023190605840134023800641ec0018011002e1a6c0048019015603942e3803d0da1000e00280070056000c3a9807e80070044015869b0006005c1858021000a171c00480070d4e100c2f580ab053e03bc07480930046062488580390d8601fc1038d3480733a7c27e8a7c8057000c0088019000e005c35385c70bd6039417e40239d0a1b0c74140198042001434d807f09fe13e401c4003802200840028019000e1a6c01584f9147a2f9401180031d32063409784c08047001c34d8021005613e427f86c309d6008c01c404780124f5421e93e5182d00f607493ed0b8e004400b80e50d9a001400386a7004e0a7c303819a804f004400b8009000e0c8c0219343007900860138021000a171c0088009000e1a9c00b80e5008e275402589a500fe056434884f7137217ac157828a809701bc0134047804e01bc0088021004e001403f804b09ee011c027815900a2001400492bd275a516a028c011002e009c00285c70012000469980510bd602fa028c011002e039400386a705fa3892027c021000a004403f8009000e014457e80ab013a025c7ca404b800e29a2023c021000a004403f801701ca009c00480070d4e011c0aa815900a217ac05580231206442c14981e10eca151c1bc86c3190602dc1ce8157034a05c408040478042001403f8009000e1a9c02380510046240c88581e10d8602dc4e7816d1c45011e00c8021000a004403f8017004e002400386a703ce04bc446845908ca19f4084831d0b76292c0df877b177222d2013c021000a009c01d830b000e021c73e40278022005c010802b004e0024003802100560db40558953000a1a9c023804b17a207843b28a49139e0cf2025c0110012001c5b5858b1f2a1b0c69a4047802200240558005000e240c2c58d328057001403f402184fa0062002c019005609f42e380090d4e012c02780471276179c01080d10009013e025804f000e021a023d2a90b8e002409786911276011c598404f927624a2025c01917ca00ac52540478bd602ac010c011002e039400386a700420bf495f83af03e21b0c0a2402b805601060088017004a09aa01bc67b08be12bc03e402b8056006401b893b000e24a45f28a3c806f24ec34d84fd000e293400c80110012001c01b9213002e261c50d8001013a28f45f28d5a8073001c51540378032001c015869b127628f45f28929006e004400b802501ca002400386a7037e442c14981e104de060c58d8056806f13f40038a4c805700440ae869a804b0044185804a803300648f48a90804717ac00483790161006600c800714c90066538801102ba00ec00c933d04d5006653884f900fe047c01d80e50b8e002435380230da20064909940f01a2049c0d783f125620d5200cca7109f2004400c807f004a012c01d80e50b8e1b440ae8d4d013602745108b1512763cc425484b1096a2c7c01b8f3b00563c1c14a83b9025e25cc16e849c806f4aa40048617030225cc3b280ad257e4a6c1df84650c5500ae58a88a9115a29c42f9800903da15a491e86810a3e114c45a8b08804b047c01d8019001200ac75b861907724e74012402b823e0024353940f01a2049c0d792b1004b) (ReplayFast.packedGroup 6 0x1c751804f00fe4694004801f07da4b6474e8e7312ba20e4713813d0e0a143c7458e590726079494d8c2100da37fc2ee84fd0a6e09442cb400780ea124a002c007000700b400b802b0006009c0028329006600640158017005a000c013800502fa09bc013811f2552006c0a3901100c2009200dc69b004e047c954801b00432054020401b804a1ebc43c853f00ad00660158017005a000c0138005030605f41948031023e4aa413780d9002a31bc9588047054e010434d8033046608b40e0887900320084347805b059e153424e80870d5600e403b40198036228c2bc949f008600641a880490ea50016018811f25520014019803501b2005401440358076009480883b90069009600d80248077205401a80608063006c08f92a90f0a05048088061000a00cc012c0691f560092015c03106462184015803300a100c601680270056005c019869b00aa0a6c04080011d46013c03f80510012012c1e0803b006208441068229007a095c02e803f14924ab2018c01b0062091202ac02b0066005c02a8ea3098209840114055805a1a6c015803318823a8c013801700c61cc40de8123188201547514063802e0b94171805580c60022016c02d00560152040c033195101fe1308050801b0034009832b1655000662080011d4501f65d6800c80f301e412a8e1309023d8a015c02b25dd01b632e8318804b006c036401f804a001c52b801f09fa3a92012c0070102009203dc0c31a6901e61b286f11c32095201bc5f3006d01ae2f9806a803343f400c4077818e0062036c0b9003100762f9801c80d3025400c40658be611d2031c2530031016e4da801880a717cc131404395b6006201ec2e9003100ee3b28018807307ac00c403183920062015c5e9003100862f380188037172c00c400f8be615f2006c6270031002e1cb839b1ef5000e00d800f0022005c006803d14ea00cc00189910b820c8c4308021085a1adc0df80ab0886002c0298d608043003c008801b001a00f453a8a910cba1ad441c8743105e421402a80330d5a00ec430899114d2008401c81551f26360c51281e1147100862cd85a30c4a01b420782f903210036015831d00421b4c008801704e2003c019803100860bfc006809501ae018a018c02b0d361b4c18e88610066006c018865d0cf6008435a88390e0a016c27c91c102aa00e42d1859b0036197435a88390e0a0044007805b09f23e1c005828310f209d4752405b80de2d745264031863a006c0378a5705da2184532402b8042006c015898d00de1a6c52b87f109fa421a015c01b00421b4c007924b00562624019805b066226041268c9122120c8c0058f488057006c3698413105e3e5c8fe806f0d3632440434021864600ea00dc06f007a0084012801b0d3613f425780330f51003e037832300760194007802b02e9003e191803b0062003a01dd18b007500c600c8031012100ae01d8065064600648c5869b110600ac048898480cb00c494b4037803200dc2d9806480bb1364024403f8796017200cca4500ee298c34d807900d2006401f8a8c80f301dc53180190d36478c4179085250e11740888a3280ef00140348a8d00321a6c33386b5105e3f5c7cb831f16662be483384fd150229543cc8a3280d31d3403480190d36199c03b8b29250e1ad45838bc5105d01de034807902aa01da034c07b04d61a6c03e802b00d101ee648826a80f31d3400c869b0cce01ec22e807f08ba006434d86670d6a20bc842935723b24efc2c0807d250e01bc03c407f8d6a20bc84291d9022213e45839287167501ee59480190d3601ec037919117e101ee34d807b00fb01bc0d4407b8d364a1c037809e80f300645c78bfb26062fc203bc031240d01c60d581ef0e6100f63458327007901b603180cd012901ae018801280d3008c7c340678022019c37588610d36005c8c58087081e19aa033c6eb10c205340088017231646f414881970072205406c80cb0b4616ac2138c7a80bf017c033802d8be600c40164067802e17cc184803104d6019c94b8a9080cf008418f806718ca2994341826114ad017e2f9805e80cb1e244a6803715a24c049ab4063812a097c06e405f8062035202dc4ff0f3d015e28481f080ab00cc0164001a7da0002029ca25013a2642000c001019d0146000841e809f00040ce404b800212ea023c001037101060008c00807b0004274403980020c0a01bc001224500ce00086f48063000437d402b80021bda013c001062d00960008a5880470004276402180022a3a00fc00118a1006e0008a9280330004545400f8002263a005c00109dd002600084f2800f00045bd400580022582001d18b28320c240be800c8003000c0008011000e13ac03240038076000418580e5000e174c872800f02d60064001900b0dc20aca001c0190012000c000803b0616096c00282130b9a398400c815500760394000869b0016174c003805f000600246518ad10166179200cc03b0002003c2e9920b144d003e001800100760c2c07286f921c9002e01d895f0001001601d8025000300141948000800b00140088001063a000c08f800904c6001c0768b05279e2b4402d804080030014001811f0012098c00080ed001e4a1c00f8aaa8003006c0078005023e00ec00380011122002c0ca8fbd03ae09bc838400b801e004400280cb2562020a000c01b001e)) (q (ReplayFast.packedGroup 4 0x64153804704660704007801b02fa2e8a00dd2a912c6019402c802280334aa4951828f009a4ac45a380df01b2032c011842709b2430c0f887fb030d002600b826f005a0004010800725524a8c001800517de05f40bc817b20120b4c02692b101b22ed4017807906c1001e34d88990002000c002802d002e039414082610d2201d401181431bce30747bf82d90966017a000c0051952001400b807f0d3600040018005252e00b4013801704de007c96c88390e86001c04c8239047a01040358017000a00b40138219050205cc0aa80091cbe0ac415b818e8013396491587470e2a03ca003c02d0d36001494b8003003e4b6441b87df0b6600040138219002e09bc072828121f23a8c00380090e620b9400c823b00d601ec00d8c411a6a10b474e8db51cb204ec0128e5f008a08940cc85db0abe17da012c2b1056e0ae420482148037504c245807c80330b5496c883b0e0e037c12683328013000c002802d004e4a5c34d800121f23a8c003801f25b220dc3ef85b3002e0a04147823300d608fc2ec8009188204e469a842d1d3a39cc2fb81e907361a541708a570ee6220c47e88568013000c05a802c800f136c02840018002055407d8003000a4a5c00b869b00fe007c96c89b710710006016801705220a6c0018005252e009c34d8001085a) (q (ReplayFast.packedGroup 3 0xc24002811f10c2019c0298155006e004a000c001005a009c00b826f0016064c00b826f005a00040058021004e000c004868f003a229400392a925461a6c44c811f000a4a5c035800f051e00343c2805f00e20b1c192817d01d5003605d896302fa0032007c64b01ca1cc45a392b1050a037c06c80cb17ae109c4ad80f5090201cc52d400b80060004004868f003a001c95492a30d36047c002802d002e0a0414d82ab028e00540cb901100c202ec4ad8bcf019601ac53981b101ea365c7bd813d001623e434a939880132264000801701ca050c00b88990586001c34d8001023e4aa40018005005a009c13780210012) (ReplayFast.packedGroup 0 0x1100020c8c001800510c20142001c003000201bc1918017005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31055 : (runProg 6 (evenMask 217) (s31055,get4 s31055 0) p31055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1976,(R Z5801 u112 112),Z1976,Z1976⟩,⟨Z2890,(R Z7214 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4228 u23 23) u87 87) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R (R Z5303 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2196,Z6214,Z2196,Z2196⟩,⟨(R u57 Z3010 57),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z453,(R (R (R Z4751 u23 23) u78 78) u87 87),Z453,Z453⟩,⟨Z1496,Z5533,Z1496,Z1496⟩,⟨Z2412,(R Z6658 u46 46),Z2412,Z2412⟩,⟨Z3323,(R Z7691 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z5062 u23 23) u87 87),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1815,(R Z5708 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z6958 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R (R Z7847 u64 64) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5255 u23 23) u87 87) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2024 u111 111),Z5831,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2907,(R Z7292 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z250,Z4298,Z250,Z250⟩,⟨Z1335,Z5352,Z1335,Z1335⟩,⟨Z2239,(R (R Z6336 u16 16) u46 46),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7484 u16 16) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z523,(R (R (R (R Z4781 u23 23) u78 78) u87 87) u124 124),Z523,Z523⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),Z5557,(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨Z2576,(R Z6733 u16 16),Z2576,Z2576⟩,⟨Z3384,(R (R Z7740 u30 30) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z5108 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5734 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1123,Z1123⟩,⟨Z2055,(R (R Z5851 u112 112) u124 124),Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R Z7366 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4546,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1381 91),(R Z5378 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6450,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3199,(R (R Z7565 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4859 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),Z5654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6829 u30 30),Z2635,Z2635⟩,⟨Z3451,(R Z7786 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z908,(R (R Z5154 u106 106) u124 124),Z908,Z908⟩,⟨(R u117 Z1905 117),(R Z5759 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),(R Z7108 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4178 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5287 u23 23) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z6046,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2949 57),(R (R Z7424 u16 16) u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4622 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1418 u27 27),Z5403,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2345 u111 111),(R (R Z6554 u30 30) u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3244,(R (R Z7648 u30 30) u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4885 u78 78) u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1763 u106 106),(R Z5677 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2673,(R (R Z6880 u46 46) u64 64),Z2673,Z2673⟩,⟨Z3550,(R Z7824 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z980 4),Z5182,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1955,(R (R Z5780 u106 106) u124 124),Z1955,Z1955⟩,⟨(R u53 Z2817 53),(R Z7163 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1033 53),(R (R Z5229 u23 23) u87 87),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1985,Z5812,Z1985,Z1985⟩,⟨Z2894,(R Z7247 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4240 u23 23) u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1311 u30 30),(R (R (R Z5307 u23 23) u87 87) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2212,(R Z6278 u46 46),Z2212,Z2212⟩,⟨(R u121 Z3037 121),(R (R Z7464 u16 16) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z464,(R (R Z4761 u78 78) u112 112),Z464,Z464⟩,⟨Z1531,(R Z5539 u124 124),Z1531,Z1531⟩,⟨Z2459,(R Z6678 u111 111),Z2459,Z2459⟩,⟨Z3341,(R (R Z7696 u30 30) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5066 u23 23) u87 87) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1822 4),(R Z5716 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6991 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3615,(R (R Z7851 u46 46) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,(R (R Z5259 u23 23) u87 87),Z1104,Z1104⟩,⟨(R Z2028 u111 111),(R Z5835 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2911,(R Z7316 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R Z276 u78 78),(R Z4409 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1339,(R Z5356 u112 112),Z1339,Z1339⟩,⟨Z2243,(R (R Z6348 u16 16) u64 64),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7500 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4792 u78 78) u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5562,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2599,(R Z6760 u46 46),Z2599,Z2599⟩,⟨Z3412,(R (R Z7747 u30 30) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z864,Z5129,Z864,Z864⟩,⟨(R u68 Z1860 68),Z5742,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7064 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1127,Z1127⟩,⟨Z2066,Z5864,Z2066,Z2066⟩,⟨(R u121 Z2936 121),(R Z7387 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4566 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1388 91),(R Z5383 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6478 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3204,Z7586,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4867 u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1720,Z5661,Z1720,Z1720⟩,⟨Z2647,(R Z6843 u30 30),Z2647,Z2647⟩,⟨Z3489,(R (R Z7793 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z915,(R Z5162 u124 124),Z915,Z915⟩,⟨(R u117 Z1913 117),(R Z5766 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),(R Z7124 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4184,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1253 57),(R (R Z5291 u23 23) u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z6086 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),(R (R Z7431 u16 16) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4670 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5409 u124 124),Z1447,Z1447⟩,⟨(R (R Z2395 u106 106) u112 112),Z6602,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3260 u111 111),(R Z7659 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4890 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1782,Z5683,Z1782,Z1782⟩,⟨Z2691,(R Z6900 u64 64),Z2691,Z2691⟩,⟨Z3566,(R (R Z7831 u64 64) u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z987 4),(R Z5191 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1962,(R (R Z5786 u106 106) u124 124),Z1962,Z1962⟩,⟨(R u117 Z2834 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z5233 u23 23) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2003,Z5816,Z2003,Z2003⟩,⟨Z2899,(R Z7275 u111 111),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4246 u23 23) u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1326,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1326,Z1326⟩,⟨Z2223,(R Z6302 u16 16),Z2223,Z2223⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7471 u16 16) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4773 u23 23) u78 78) u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5544 u106 106) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6694 u46 46),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3355,(R Z7726 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5072 u23 23) u87 87),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1831 4),(R Z5722 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z7018 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R (R Z5263 u23 23) u87 87),Z1110,Z1110⟩,⟨Z2033,(R Z5839 u112 112),Z2033,Z2033⟩,⟨(R u57 Z2920 57),(R Z7342 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4485 u112 112),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u91 Z1372 91),Z5364,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2253,Z6370,Z2253,Z2253⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7511 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4819 u78 78) u112 112),Z546,Z546⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5568 u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2606,(R Z6787 u16 16),Z2606,Z2606⟩,⟨Z3422,(R (R Z7760 u30 30) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z887,Z5137,Z887,Z887⟩,⟨Z1865,Z5748,Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R Z7077 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z3983 u23 23) u78 78) u87 87),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u32 Z1202 32),(R (R Z5279 u23 23) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2078 u112 112),(R Z5872 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2940 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4579 u106 106) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1392 91),Z5391,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2318 u46 46),Z6502,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3209,(R Z7639 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z592 68),(R Z4875 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1735,(R Z5666 u106 106),Z1735,Z1735⟩,⟨Z2660,(R Z6852 u46 46),Z2660,Z2660⟩,⟨Z3498,Z7806,Z3498,Z3498⟩⟩,⟨⟨(R u91 Z945 91),Z5168,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1928,(R (R Z5770 u106 106) u112 112),Z1928,Z1928⟩,⟨(R u117 Z2786 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4206 u23 23) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5295 u23 23) u87 87) u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),(R Z6110 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z7440 u16 16) u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4683 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),Z5417,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6618 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7675 u111 111),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4895 u78 78) u124 124),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1792,(R Z5691 u112 112),Z1792,Z1792⟩,⟨Z2699,(R Z6928 u46 46),Z2699,Z2699⟩,⟨Z3581,Z7835,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5199 u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,Z5792,Z1968,Z1968⟩,⟨(R u117 Z2846 117),(R Z7189 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5249 u23 23) u87 87),Z1076,Z1076⟩,⟨Z2010,Z5824,Z2010,Z2010⟩,⟨Z2903,(R Z7286 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z228,(R (R Z4251 u23 23) u87 87),Z228,Z228⟩,⟨Z1330,Z5332,Z1330,Z1330⟩,⟨Z2235,(R Z6322 u16 16),Z2235,Z2235⟩,⟨(R Z3074 u64 64),(R (R Z7479 u16 16) u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z4777 u23 23) u78 78) u87 87) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1551 u78 78),(R Z5550 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6706 u64 64) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R (R Z7731 u64 64) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z5104,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5726,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z7028 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R Z5267 u23 23) u87 87),Z1116,Z1116⟩,⟨Z2051,(R Z5846 u112 112),Z2051,Z2051⟩,⟨(R u57 Z2928 57),(R Z7357 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4508,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u91 Z1376 91),Z5372,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2259,Z6406,Z2259,Z2259⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7530 u30 30) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4845 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z5576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6798,Z2611,Z2611⟩,⟨Z3428,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z895,Z5147,Z895,Z895⟩,⟨(R u53 Z1885 53),(R Z5753 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R Z7085 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4122 u23 23) u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5283 u23 23) u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R (R Z7410 u16 16) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4608,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1406 32),(R Z5398 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2328,(R Z6538 u30 30),Z2328,Z2328⟩,⟨(R Z3233 u64 64),(R Z7644 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z609,(R Z4879 u78 78),Z609,Z609⟩,⟨Z1744,(R Z5671 u106 106),Z1744,Z1744⟩,⟨Z2667,(R Z6873 u64 64),Z2667,Z2667⟩,⟨Z3505,(R (R Z7816 u64 64) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z970,(R Z5174 u112 112),Z970,Z970⟩,⟨(R Z1949 u46 46),(R Z5775 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R Z7144 u64 64),Z2806,Z2806⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4218 u23 23) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5299 u23 23) u87 87),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2161 u46 46),(R Z6166 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,(R (R Z7448 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨Z436,Z4707,Z436,Z436⟩,⟨Z1481,Z5528,Z1481,Z1481⟩,⟨Z2404,(R Z6638 u46 46),Z2404,Z2404⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7682 u46 46) u111 111),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4902 u78 78) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1805,Z5701,Z1805,Z1805⟩,⟨(R Z2716 u124 124),(R Z6941 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3591,(R (R Z7841 u64 64) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5205 u23 23) u87 87) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1972,(R Z5796 u112 112),Z1972,Z1972⟩,⟨(R Z2881 u64 64),(R Z7197 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5226 u23 23) u87 87),Z1023,Z1023⟩,⟨Z1977,Z5806,Z1977,Z1977⟩,⟨Z2891,(R Z7226 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4230 u23 23) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1296,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1296,Z1296⟩,⟨Z2198,(R Z6222 u111 111),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R (R Z7457 u16 16) u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z459,(R Z4757 u78 78),Z459,Z459⟩,⟨Z1497,(R Z5535 u112 112),Z1497,Z1497⟩,⟨Z2413,Z6666,Z2413,Z2413⟩,⟨Z3331,(R Z7692 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1816,(R Z5713 u106 106),Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z6970 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3611,(R Z7848 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),(R (R Z5256 u23 23) u87 87),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2025 u111 111),(R Z5832 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2908,(R (R Z7297 u16 16) u30 30),Z2908,Z2908⟩⟩,⟨⟨Z251,(R Z4302 u124 124),Z251,Z251⟩,⟨Z1336,(R Z5353 u106 106),Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R (R Z6338 u16 16) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R (R Z4782 u23 23) u78 78) u87 87),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5558,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2581,Z6734,Z2581,Z2581⟩,⟨Z3385,(R Z7743 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R Z5112 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z7036 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1124,Z1124⟩,⟨Z2059,(R Z5852 u112 112),Z2059,Z2059⟩,⟨(R u121 Z2933 121),(R Z7369 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4551,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1384 91),(R (R Z5379 u106 106) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6454 u30 30),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3200,Z7567,Z3200,Z3200⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4862 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1703 65),(R Z5656 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z6835 u46 46),Z2639,Z2639⟩,⟨Z3456,(R Z7787 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z911,(R Z5156 u106 106),Z911,Z911⟩,⟨(R u117 Z1907 117),(R Z5760 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z7114 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4181,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),(R (R Z5288 u23 23) u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z6058,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z7428 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4650 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1422 91),Z5404,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2346,(R Z6562 u30 30),Z2346,Z2346⟩,⟨Z3246,(R (R Z7649 u30 30) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4887 u78 78) u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1764 u106 106),Z5678,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2677,(R (R Z6882 u64 64) u111 111),Z2677,Z2677⟩,⟨Z3555,(R Z7826 u64 64),Z3555,Z3555⟩⟩,⟨⟨(R u4 Z982 4),Z5183,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,(R Z5782 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z7166 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1041 53),(R (R Z5230 u23 23) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1986,Z5813,Z1986,Z1986⟩,⟨Z2895,(R (R Z7254 u30 30) u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4241 u23 23) u87 87) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1316,(R (R Z5308 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2213,(R Z6290 u64 64),Z2213,Z2213⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7467 u16 16) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4768 u23 23) u78 78) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1533,Z5540,Z1533,Z1533⟩,⟨(R (R Z2475 u46 46) u64 64),Z6682,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3351,(R Z7719 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5067 u23 23) u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1825 4),Z5717,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3616,(R (R Z7852 u64 64) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z5260 u23 23) u87 87),Z1105,Z1105⟩,⟨(R Z2029 u111 111),(R Z5836 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2914 57),(R Z7328 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4410 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1340,Z5359,Z1340,Z1340⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7501,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4794 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1611 32),(R Z5563 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2600,(R Z6775 u46 46),Z2600,Z2600⟩,⟨Z3413,(R (R Z7753 u30 30) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z879,(R Z5131 u112 112),Z879,Z879⟩,⟨(R u68 Z1862 68),Z5745,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7069 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3907 u23 23) u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1128,Z1128⟩,⟨Z2068,Z5865,Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z7388 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4573 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1389 91),(R Z5387 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6490 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3205,(R (R Z7596 u30 30) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z587 68),(R Z4868 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1726,Z5662,Z1726,Z1726⟩,⟨Z2648,(R (R Z6844 u30 30) u46 46),Z2648,Z2648⟩,⟨Z3491,(R (R Z7795 u64 64) u111 111),Z3491,Z3491⟩⟩,⟨⟨Z917,Z5163,Z917,Z917⟩,⟨(R u117 Z1914 117),(R Z5767 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),(R Z7127 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4186,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5292 u23 23) u87 87) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),Z6094,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2954 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4672 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),(R Z5412 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6606,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R Z3261 u111 111),(R Z7666 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z645,(R (R Z4891 u78 78) u124 124),Z645,Z645⟩,⟨Z1787,Z5686,Z1787,Z1787⟩,⟨Z2692,Z6904,Z2692,Z2692⟩,⟨Z3568,(R Z7832 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5194 u23 23) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R (R Z5787 u106 106) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2835 117),(R Z7172 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R Z5234 u23 23) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2004,(R Z5817 u112 112),Z2004,Z2004⟩,⟨Z2900,(R Z7277 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4247 u23 23) u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1327,(R (R Z5312 u23 23) u87 87),Z1327,Z1327⟩,⟨Z2224,(R Z6306 u16 16),Z2224,Z2224⟩,⟨Z3060,(R (R Z7475 u16 16) u46 46),Z3060,Z3060⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R (R Z4774 u23 23) u78 78) u87 87) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1548 u96 96),(R Z5547 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6697 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,(R (R Z7727 u46 46) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5080,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1833 4),Z5723,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7021 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,(R (R Z5264 u23 23) u87 87),Z1113,Z1113⟩,⟨Z2038,(R Z5842 u112 112),Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z7343 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4486 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1373 91),(R Z5366 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2254,(R Z6386 u46 46),Z2254,Z2254⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7518 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4838 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5569 u112 112) u124 124),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2607,(R (R Z6789 u16 16) u46 46),Z2607,Z2607⟩,⟨Z3424,(R Z7761 u30 30),Z3424,Z3424⟩⟩,⟨⟨Z888,Z5139,Z888,Z888⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R (R Z7078 u16 16) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3984 u23 23) u78 78) u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1205 u23 23),(R (R Z5280 u23 23) u87 87),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2080 u112 112),(R Z5970 u16 16),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2942 121),(R (R Z7396 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4580 u106 106) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1393 91),Z5393,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2319 u46 46),(R Z6518 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩,⟨⟨Z595,(R (R Z4876 u78 78) u112 112),Z595,Z595⟩,⟨Z1736,(R Z5667 u106 106),Z1736,Z1736⟩,⟨Z2661,(R Z6855 u64 64),Z2661,Z2661⟩,⟨Z3500,Z7810,Z3500,Z3500⟩⟩,⟨⟨(R u91 Z952 91),(R Z5169 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1937,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R (R Z7134 u30 30) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4210 u23 23) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5296 u23 23) u87 87) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2158 u46 46),(R Z6130 u30 30),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2979 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4690,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R Z5522 u106 106),Z1473,Z1473⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6622,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7677 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4897 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1796,(R Z5692 u112 112),Z1796,Z1796⟩,⟨(R Z2713 u124 124),(R Z6934 u16 16),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3585,(R Z7836 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5200 u23 23) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,(R Z5793 u124 124),Z1969,Z1969⟩,⟨Z2859,(R Z7191 u16 16),Z2859,Z2859⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5250 u23 23) u87 87),Z1082,Z1082⟩,⟨Z2013,Z5827,Z2013,Z2013⟩,⟨Z2904,(R (R Z7287 u46 46) u111 111),Z2904,Z2904⟩⟩,⟨⟨Z242,(R (R Z4252 u23 23) u87 87),Z242,Z242⟩,⟨Z1331,(R Z5333 u112 112),Z1331,Z1331⟩,⟨(R Z2236 u111 111),(R Z6326 u16 16),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3075 u64 64),(R (R Z7480 u16 16) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4778 u23 23) u78 78) u87 87),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5552 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7735 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z828 1),(R Z5105 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1838 4),Z5728,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z7030 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1117,Z1117⟩,⟨Z2052,(R (R Z5847 u112 112) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R (R Z7358 u30 30) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,Z4520,Z334,Z334⟩,⟨(R u91 Z1377 91),(R Z5373 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2264,Z6418,Z2264,Z2264⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7561 u46 46) u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4852 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z5583,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6819 u30 30),Z2613,Z2613⟩,⟨Z3430,(R (R Z7766 u30 30) u111 111),Z3430,Z3430⟩⟩,⟨⟨Z899,(R Z5148 u106 106),Z899,Z899⟩,⟨(R u53 Z1888 53),(R Z5756 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2759 53),Z7087,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4126,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5284 u23 23) u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),(R Z6014 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R (R Z7413 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z379 68),(R Z4612 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),(R Z5399 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2330,(R Z6546 u30 30),Z2330,Z2330⟩,⟨(R Z3234 u64 64),(R Z7645 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,(R Z4882 u78 78),Z618,Z618⟩,⟨(R Z1760 u106 106),Z5672,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,(R Z6874 u46 46),Z2668,Z2668⟩,⟨Z3527,(R Z7819 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z973 4),(R Z5176 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1951,(R (R Z5776 u106 106) u124 124),Z1951,Z1951⟩,⟨(R u53 Z2807 53),(R Z7148 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4220 u23 23) u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5300 u23 23) u87 87) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2162 u46 46),(R Z6174 u16 16),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3000 57),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z440,Z4720,Z440,Z440⟩,⟨Z1487,Z5530,Z1487,Z1487⟩,⟨Z2406,(R Z6642 u111 111),Z2406,Z2406⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7683 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4903 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨(R Z2717 u124 124),(R (R Z6942 u16 16) u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3593,(R Z7842 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5207 u23 23) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,(R Z5798 u112 112),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R (R Z7198 u16 16) u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1030 53),(R (R Z5227 u23 23) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1982,Z5810,Z1982,Z1982⟩,⟨Z2892,(R Z7228 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4234 u23 23) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R (R Z5305 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2207,(R Z6234 u16 16),Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R (R Z7460 u16 16) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z461,(R (R Z4758 u78 78) u106 106),Z461,Z461⟩,⟨Z1498,Z5536,Z1498,Z1498⟩,⟨Z2415,(R Z6670 u64 64),Z2415,Z2415⟩,⟨Z3337,(R (R Z7693 u30 30) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5064 u23 23) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R (R Z5714 u106 106) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R Z6972 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R (R Z7849 u46 46) u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R (R Z5257 u23 23) u87 87),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2026,Z5833,Z2026,Z2026⟩,⟨Z2909,(R (R Z7303 u16 16) u46 46),Z2909,Z2909⟩⟩,⟨⟨Z264,(R Z4303 u124 124),Z264,Z264⟩,⟨Z1337,Z5354,Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R Z6342 u16 16),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4783 u23 23) u78 78) u87 87),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u91 Z1592 91),(R Z5559 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2582,Z6740,Z2582,Z2582⟩,⟨Z3386,(R (R Z7744 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z5114,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5736 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z7038 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1125,Z1125⟩,⟨Z2060,Z5856,Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R Z7373 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4552,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1386 91),(R Z5381 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6456 u30 30),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3202,(R Z7568 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4864 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1706,Z5659,Z1706,Z1706⟩,⟨Z2645,(R Z6838 u64 64),Z2645,Z2645⟩,⟨Z3458,(R Z7790 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z913,Z5157,Z913,Z913⟩,⟨(R u117 Z1909 117),(R (R Z5761 u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2780 117),(R Z7117 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4182,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,(R (R (R Z5289 u23 23) u87 87) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6070,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R Z7429 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4656 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1423 91),(R Z5405 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2347 u111 111),(R (R Z6566 u30 30) u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3258 u111 111),(R Z7650 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4888 u78 78) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨Z2680,(R Z6883 u64 64),Z2680,Z2680⟩,⟨Z3563,(R (R Z7827 u46 46) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z984 4),(R Z5184 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,(R (R Z5783 u106 106) u124 124),Z1959,Z1959⟩,⟨(R u53 Z2820 53),(R (R Z7167 u46 46) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R Z5231 u23 23) u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,(R Z5814 u124 124),Z1995,Z1995⟩,⟨Z2896,(R (R Z7256 u30 30) u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4242 u23 23) u87 87) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1319,(R (R Z5309 u23 23) u87 87),Z1319,Z1319⟩,⟨Z2217,(R Z6294 u16 16),Z2217,Z2217⟩,⟨(R u121 Z3039 121),(R Z7469 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4770 u23 23) u78 78) u87 87),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1535,Z5541,Z1535,Z1535⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6685 u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3352,(R Z7722 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z5070 u23 23) u87 87) u124 124),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1827 4),(R Z5718 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z7008 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R (R Z5261 u23 23) u87 87) u112 112),Z1107,Z1107⟩,⟨Z2030,Z5837,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7333 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4411 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1368 91),(R Z5360 u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2247,Z6354,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7502 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4816 u78 78) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5565,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6781 u16 16),Z2601,Z2601⟩,⟨Z3417,(R Z7754 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z882,Z5134,Z882,Z882⟩,⟨(R u68 Z1863 68),Z5746,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z7071 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3981 u23 23) u78 78) u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R (R Z5277 u23 23) u87 87),Z1182,Z1182⟩,⟨Z2072,Z5868,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z7391 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4575 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1390 91),Z5389,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,(R Z6492 u64 64),Z2295,Z2295⟩,⟨Z3206,(R (R Z7629 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4869 u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1729,(R Z5663 u106 106),Z1729,Z1729⟩,⟨Z2649,(R (R Z6845 u30 30) u111 111),Z2649,Z2649⟩,⟨Z3493,(R Z7796 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5164,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u117 Z1917 117),(R (R Z5768 u106 106) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R Z7131 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4190 u23 23) u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1256 u27 27),(R (R (R Z5293 u23 23) u87 87) u112 112),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2140,(R Z6098 u64 64),Z2140,Z2140⟩,⟨(R u57 Z2955 57),(R (R Z7434 u16 16) u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4679,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),Z5414,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6610,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R Z3263 u111 111),(R Z7672 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4893 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1788,(R Z5687 u112 112),Z1788,Z1788⟩,⟨Z2693,(R Z6914 u111 111),Z2693,Z2693⟩,⟨Z3569,(R Z7833 u46 46),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5197 u23 23) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,(R Z5788 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z7184 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z5247 u23 23) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,(R Z5819 u112 112),Z2007,Z2007⟩,⟨Z2901,(R Z7280 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4248 u23 23) u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1328,(R Z5330 u106 106),Z1328,Z1328⟩,⟨Z2225,(R (R Z6310 u16 16) u30 30),Z2225,Z2225⟩,⟨Z3072,(R (R Z7476 u16 16) u111 111),Z3072,Z3072⟩⟩,⟨⟨Z493,(R (R (R Z4775 u23 23) u78 78) u87 87),Z493,Z493⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5548 u106 106) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,(R Z7728 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5081 u112 112),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1834 4),Z5724,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z7023 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R (R Z5265 u23 23) u87 87) u124 124),Z1114,Z1114⟩,⟨Z2042,(R Z5843 u112 112),Z2042,Z2042⟩,⟨(R u57 Z2922 57),(R Z7349 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4487 u112 112),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u91 Z1374 91),Z5369,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2255,Z6394,Z2255,Z2255⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7520,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4839 u78 78) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,(R Z5570 u112 112),Z1659,Z1659⟩,⟨Z2608,(R (R Z6792 u16 16) u64 64),Z2608,Z2608⟩,⟨Z3425,(R (R Z7762 u30 30) u64 64),Z3425,Z3425⟩⟩,⟨⟨Z890,(R Z5141 u112 112),Z890,Z890⟩,⟨(R u53 Z1874 53),(R Z5751 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R (R Z7081 u16 16) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4022 u78 78) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1221,(R (R Z5281 u23 23) u87 87),Z1221,Z1221⟩,⟨(R Z2081 u112 112),Z5974,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7397 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4584 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z5396,Z1394,Z1394⟩,⟨(R Z2320 u46 46),Z6526,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3231,(R Z7642 u64 64),Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4877 u78 78),Z599,Z599⟩,⟨Z1738,(R (R Z5669 u106 106) u124 124),Z1738,Z1738⟩,⟨Z2665,(R Z6859 u46 46),Z2665,Z2665⟩,⟨Z3501,(R (R Z7812 u46 46) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u91 Z958 91),Z5171,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1945 u46 46),(R (R Z5773 u106 106) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5297 u23 23) u87 87) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z6138,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z7444 u16 16) u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4692,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z5523,Z1476,Z1476⟩,⟨Z2402,(R Z6626 u64 64),Z2402,Z2402⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7678 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4898 u78 78) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1802,(R Z5695 u124 124),Z1802,Z1802⟩,⟨(R Z2714 u124 124),(R (R Z6936 u16 16) u30 30),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3586,(R (R Z7837 u46 46) u111 111),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5201 u23 23) u87 87) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1970,Z5794,Z1970,Z1970⟩,⟨Z2878,(R (R Z7192 u16 16) u30 30),Z2878,Z2878⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R (R (R Z5251 u23 23) u87 87) u112 112),Z1088,Z1088⟩,⟨Z2016,(R Z5829 u124 124),Z2016,Z2016⟩,⟨Z2905,(R (R Z7289 u46 46) u64 64),Z2905,Z2905⟩⟩,⟨⟨Z248,(R Z4275 u106 106),Z248,Z248⟩,⟨Z1332,Z5336,Z1332,Z1332⟩,⟨(R Z2237 u111 111),(R Z6330 u16 16),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3078 u64 64),(R (R Z7482 u16 16) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R (R Z4779 u23 23) u78 78) u87 87),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6716 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R Z7736 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),Z5106,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z5729 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R (R Z7031 u46 46) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R (R Z5269 u23 23) u87 87) u106 106),Z1119,Z1119⟩,⟨Z2053,(R Z5848 u112 112),Z2053,Z2053⟩,⟨(R u121 Z2930 121),(R (R Z7359 u30 30) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4526 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1378 91),(R Z5374 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2266,Z6442,Z2266,Z2266⟩,⟨Z3196,(R Z7562 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u4 Z566 4),(R Z4853 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1694 65),(R Z5585 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6825 u46 46),Z2623,Z2623⟩,⟨Z3445,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3445,Z3445⟩⟩,⟨⟨Z901,(R (R Z5150 u106 106) u112 112),Z901,Z901⟩,⟨(R u117 Z1900 117),(R Z5757 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R Z7091 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4166,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1231 u87 87),(R (R (R Z5285 u23 23) u87 87) u112 112),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2089 57),(R Z6026 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R (R Z7419 u16 16) u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4619,Z387,Z387⟩,⟨Z1409,(R Z5401 u112 112),Z1409,Z1409⟩,⟨(R Z2342 u111 111),(R Z6549 u30 30),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3235 u64 64),(R Z7646 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4883 u78 78) u112 112),Z619,Z619⟩,⟨Z1761,(R Z5673 u112 112),Z1761,Z1761⟩,⟨Z2671,(R Z6877 u64 64),Z2671,Z2671⟩,⟨Z3531,(R Z7820 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z976 4),(R Z5177 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1952,(R Z5778 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2808 53),(R Z7159 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3741⟩⟩,⟨⟨⟨Z175,(R (R Z4222 u23 23) u87 87),Z175,Z175⟩,⟨(R u121 Z1279 121),(R (R Z5301 u23 23) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R (R (R Z7450 u16 16) u30 30) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z447,(R Z4727 u124 124),Z447,Z447⟩,⟨Z1490,Z5531,Z1490,Z1490⟩,⟨Z2407,(R Z6650 u64 64),Z2407,Z2407⟩,⟨Z3317,(R (R Z7684 u46 46) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z5059 u23 23) u87 87),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1813,(R Z5706 u124 124),Z1813,Z1813⟩,⟨(R Z2718 u124 124),(R (R Z6943 u16 16) u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3594,(R (R Z7843 u46 46) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5223 u23 23) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1974,(R (R Z5799 u112 112) u124 124),Z1974,Z1974⟩,⟨(R Z2884 u64 64),(R (R Z7199 u16 16) u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5228 u23 23) u87 87) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R Z5811 u124 124),Z1984,Z1984⟩,⟨Z2893,(R Z7237 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4238 u23 23) u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1310 u30 30),(R (R Z5306 u23 23) u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2210,Z6262,Z2210,Z2210⟩,⟨(R u121 Z3036 121),(R Z7463 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z462,(R Z4760 u78 78),Z462,Z462⟩,⟨Z1499,Z5538,Z1499,Z1499⟩,⟨Z2418,(R Z6674 u46 46),Z2418,Z2418⟩,⟨Z3339,(R (R Z7694 u30 30) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5065 u23 23) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R Z5715 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3614,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R (R (R Z5258 u23 23) u87 87) u106 106),Z1103,Z1103⟩,⟨(R Z2027 u111 111),Z5834,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2910,(R (R Z7306 u16 16) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z275 u78 78),Z4388,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1338,Z5355,Z1338,Z1338⟩,⟨Z2242,(R (R Z6346 u16 16) u64 64),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7488 u16 16) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4789 u78 78) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u79 Z1595 79),Z5560,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2585,(R Z6744 u46 46),Z2585,Z2585⟩,⟨Z3390,(R (R Z7745 u30 30) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z859,(R Z5128 u106 106),Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5737 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z7052 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1126,Z1126⟩,⟨Z2062,Z5859,Z2062,Z2062⟩,⟨(R u121 Z2935 121),(R Z7384 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4556 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1387 91),Z5382,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6462,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3203,Z7576,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1712,(R Z5660 u124 124),Z1712,Z1712⟩,⟨Z2646,(R Z6839 u30 30),Z2646,Z2646⟩,⟨Z3488,(R (R Z7791 u46 46) u111 111),Z3488,Z3488⟩⟩,⟨⟨Z914,(R Z5158 u112 112),Z914,Z914⟩,⟨(R u117 Z1911 117),(R (R Z5765 u106 106) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2781 117),(R Z7118 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4183,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R (R Z5290 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),(R (R Z7430 u16 16) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4666 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5408,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2382,(R (R Z6568 u30 30) u64 64),Z2382,Z2382⟩,⟨Z3259,(R (R Z7651 u30 30) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z640 79),(R Z4889 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1776,(R Z5680 u112 112),Z1776,Z1776⟩,⟨Z2681,(R Z6897 u46 46),Z2681,Z2681⟩,⟨Z3564,(R (R Z7829 u46 46) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z986 4),Z5186,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,(R Z5785 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2833 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1998,(R Z5815 u124 124),Z1998,Z1998⟩,⟨Z2897,(R Z7271 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4243 u23 23) u87 87) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1325,(R (R (R Z5310 u23 23) u87 87) u124 124),Z1325,Z1325⟩,⟨Z2219,(R Z6298 u16 16),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7470 u16 16) u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4772 u23 23) u78 78) u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1544,(R Z5542 u106 106),Z1544,Z1544⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6686 u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3353,(R Z7723 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5071 u23 23) u87 87),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1828 4),Z5721,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z7015 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3618⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1108,(R (R Z5262 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2032,(R Z5838 u112 112),Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R Z7339 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,(R Z4412 u124 124),Z281,Z281⟩,⟨(R u91 Z1370 91),Z5362,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2248,(R Z6362 u30 30),Z2248,Z2248⟩,⟨Z3158,Z7510,Z3158,Z3158⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4818 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5567 u112 112),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2602,(R (R Z6783 u16 16) u30 30),Z2602,Z2602⟩,⟨Z3420,(R (R Z7758 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z885,Z5136,Z885,Z885⟩,⟨(R u68 Z1864 68),(R Z5747 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R (R Z7072 u16 16) u30 30),Z2753,Z2753⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z3982 u23 23) u78 78) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),(R (R (R Z5278 u23 23) u87 87) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2077 u112 112),(R Z5869 u124 124),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2939 121),(R (R Z7392 u46 46) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4576 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1391 91),(R Z5390 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2316 u46 46),(R Z6494 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3207,(R Z7633 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z590 68),(R Z4874 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1734,(R (R Z5665 u106 106) u112 112),Z1734,Z1734⟩,⟨Z2658,(R (R Z6847 u30 30) u64 64),Z2658,Z2658⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩,⟨⟨(R Z941 u27 27),(R Z5165 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1924,(R (R Z5769 u106 106) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z7132 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4198 u23 23) u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5294 u23 23) u87 87) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2151,(R Z6100 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R Z7439 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4682 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R Z5416 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6614 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3292,(R Z7674 u46 46),Z3292,Z3292⟩⟩,⟨⟨Z657,(R Z4894 u78 78),Z657,Z657⟩,⟨Z1789,(R Z5689 u112 112),Z1789,Z1789⟩,⟨Z2698,(R Z6916 u64 64),Z2698,Z2698⟩,⟨Z3570,(R Z7834 u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z5789 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z7188 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5248 u23 23) u87 87) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2009,(R Z5822 u112 112),Z2009,Z2009⟩,⟨Z2902,(R Z7282 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z225,(R (R Z4250 u23 23) u87 87),Z225,Z225⟩,⟨Z1329,Z5331,Z1329,Z1329⟩,⟨Z2230,(R Z6318 u16 16),Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R (R Z7478 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4776 u23 23) u78 78) u87 87),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5549 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6700 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R (R Z7729 u46 46) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5087,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1836 4),(R Z5725 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z7026 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z5266 u23 23) u87 87),Z1115,Z1115⟩,⟨Z2044,(R (R Z5844 u112 112) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2927 57),(R Z7352 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4506,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u91 Z1375 91),(R Z5370 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2256,(R Z6398 u64 64),Z2256,Z2256⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7528 u30 30) u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4842 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R Z5571 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6794,Z2609,Z2609⟩,⟨Z3427,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z894,Z5144,Z894,Z894⟩,⟨(R u53 Z1879 53),Z5752,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z7083,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4024 u78 78) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1224,(R (R (R Z5282 u23 23) u87 87) u124 124),Z1224,Z1224⟩,⟨(R Z2082 u112 112),(R Z5990 u30 30),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2944 121),(R (R Z7407 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4596 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1405 32),(R Z5397 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2321,(R Z6530 u64 64),Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z7643 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z607,(R Z4878 u78 78),Z607,Z607⟩,⟨Z1741,(R Z5670 u106 106),Z1741,Z1741⟩,⟨Z2666,(R Z6870 u46 46),Z2666,Z2666⟩,⟨Z3503,(R (R Z7814 u46 46) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z966 u87 87),(R Z5172 u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1948 u46 46),(R Z5774 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2789 117),(R Z7141 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4216 u23 23) u87 87) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5298 u23 23) u87 87),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2160,(R Z6154 u46 46),Z2160,Z2160⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7447 u16 16) u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4705,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,(R Z5525 u112 112),Z1479,Z1479⟩,⟨Z2403,Z6634,Z2403,Z2403⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7681 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4900 u78 78),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1803,Z5700,Z1803,Z1803⟩,⟨Z2715,(R Z6940 u16 16),Z2715,Z2715⟩,⟨Z3589,(R (R Z7839 u46 46) u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5203 u23 23) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1971,Z5795,Z1971,Z1971⟩,⟨(R Z2880 u64 64),(R Z7194 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5254 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2022,Z5830,Z2022,Z2022⟩,⟨Z2906,(R (R Z7291 u64 64) u111 111),Z2906,Z2906⟩⟩,⟨⟨Z249,Z4290,Z249,Z249⟩,⟨Z1334,Z5339,Z1334,Z1334⟩,⟨(R Z2238 u111 111),(R (R Z6334 u16 16) u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7483 u16 16) u46 46) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z522 91),(R (R (R Z4780 u23 23) u78 78) u87 87),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u32 Z1557 32),(R Z5556 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,(R Z6727 u46 46),Z2560,Z2560⟩,⟨Z3382,(R (R Z7737 u30 30) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z5107,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5731,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,(R (R (R (R Z5270 u23 23) u87 87) u106 106) u112 112),Z1120,Z1120⟩,⟨Z2054,(R Z5849 u112 112),Z2054,Z2054⟩,⟨(R u121 Z2931 121),(R (R Z7361 u30 30) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4528 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1379 91),(R (R Z5375 u106 106) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2267,(R Z6446 u64 64),Z2267,Z2267⟩,⟨Z3197,(R (R Z7563 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z574 68),(R Z4855 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),Z5586,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6828 u64 64),Z2634,Z2634⟩,⟨Z3446,(R (R Z7768 u30 30) u64 64),Z3446,Z3446⟩⟩,⟨⟨Z905,(R Z5153 u106 106),Z905,Z905⟩,⟨(R u117 Z1903 117),(R (R Z5758 u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R Z7094 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4170,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5286 u23 23) u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2095 57),(R Z6042 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R (R Z7422 u16 16) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4620,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1413 32),(R Z5402 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2344 u111 111),(R Z6550 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3237,(R Z7647 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4884 u78 78) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1762 u106 106),Z5676,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,(R (R Z6878 u46 46) u111 111),Z2672,Z2672⟩,⟨Z3533,(R Z7822 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R u4 Z978 4),Z5179,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,(R Z5779 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R Z7162 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4226 u23 23) u87 87) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R (R Z5302 u23 23) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨(R u57 Z3002 57),(R (R Z7451 u16 16) u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z450,Z4732,Z450,Z450⟩,⟨Z1495,(R Z5532 u106 106),Z1495,Z1495⟩,⟨Z2409,Z6654,Z2409,Z2409⟩,⟨Z3319,(R (R Z7686 u64 64) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z5061 u23 23) u87 87),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1814,Z5707,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,(R (R Z7845 u46 46) u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5224 u23 23) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1975,(R Z5800 u112 112),Z1975,Z1975⟩,⟨(R Z2885 u64 64),(R (R Z7201 u16 16) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31055 ok31055)
