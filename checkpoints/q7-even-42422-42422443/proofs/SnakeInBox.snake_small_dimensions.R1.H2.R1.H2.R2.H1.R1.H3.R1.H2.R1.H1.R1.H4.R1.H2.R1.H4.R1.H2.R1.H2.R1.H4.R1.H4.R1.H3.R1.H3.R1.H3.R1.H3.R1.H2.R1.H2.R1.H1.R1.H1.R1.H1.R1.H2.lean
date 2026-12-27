import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26919 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035945571099918422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 6051198666989325418510) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 936853186433122366) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 1116992771199516718) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 1022425977131155478) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398294605) (lf 7305766415188206534670) (lf 51133398294605) (lf 51133398294605)) (node (lf 1148555360443678942) (lf 999889283538452516) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 84023517546404981246148614) (lf 139650057355316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139650796044470) (lf 124807320944700) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709958095056) (lf 792714902304587796) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522875) (lf 990896377800671292) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 139651667968076) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 8191029985643268849676) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 990874387568066582) (lf 1958125) (lf 1958125)) (lf 3359091))) (node (node (node (lf 106501) (lf 15301640199) (lf 106501) (lf 106501)) (node (lf 1062946280693907596) (lf 124804905664524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 675618013457858574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 738678303577374752) (lf 2023543) (lf 2023543))) (node (node (lf 9664848006) (lf 688174) (lf 9664848006) (lf 9664848006)) (node (lf 105015642841239) (lf 138001461231678) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 8191345238716696985614) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 855775194571587622) (lf 3211529) (lf 3211529))) (node (node (lf 3825475609) (lf 1144014369366638646) (lf 3825475609) (lf 3825475609)) (node (lf 55531042021443) (lf 1022431477910601798) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 999880487445430292) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457359) (lf 1044957166320730172) (lf 3457359) (lf 3457359))) (node (node (lf 125906229502117) (lf 14630469710) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849485) (lf 7674566187574735667212) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 936831191771381782) (lf 7315693613) (lf 7315693613)) (lf 3473791))) (node (node (node (lf 1630343) (lf 918828887084220460) (lf 1630343) (lf 1630343)) (node (lf 1369121227708629008) (lf 1022408384407977998) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 66526426882133) (lf 999883789201817614) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 1044923081459990560) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940559) (lf 8264961099116549947444) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665770) (lf 124805307891744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604055) (lf 84672327942164) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 882802289893998640) (lf 3195173) (lf 3195173))) (node (node (lf 4093911053) (lf 139650191573046) (lf 4093911053) (lf 4093911053)) (node (lf 98530627489893313900199942) (lf 693632417335984140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 720660612841209878) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 8191291225207982391364) (lf 3178841) (lf 3178841))) (node (node (lf 1035927981061849222) (lf 1026943867054456916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232238784527) (lf 792710506137124876) (lf 52232238784527) (lf 52232238784527)) (node (lf 2089199) (lf 855774099489144868) (lf 2089199) (lf 2089199)) (lf 376839))) (node (node (node (lf 1646737) (lf 117659287601196) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 124804502355988) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350227) (lf 747675607495917582) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905708437736) (lf 8560036937906308562980) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161240211) (lf 12080234548) (lf 14161240211) (lf 14161240211)) (node (lf 4094074925) (lf 1022421580158320678) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 8191075026037589147668) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 990896377800671288) (lf 3424565) (lf 3424565))) (node (node (lf 4228046863) (lf 125356808634426) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 666609714423037964) (lf 5973352521) (lf 5973352521)) (node (lf 15638257833) (lf 8191075027137100775446) (lf 15638257833) (lf 15638257833)) (lf 3424613)) (node (node (lf 15637749925) (lf 123159664394326) (lf 15637749925) (lf 15637749925)) (node (lf 15101206733) (lf 8117423153333391573004) (lf 15101206733) (lf 15101206733)) (node (lf 974931) (lf 10335256632) (lf 974931) (lf 974931)) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 9150621013826612281444) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 666610814203101198) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 107762475008068) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835723) (lf 12482723886) (lf 112711552835723) (lf 112711552835723)) (node (lf 134152566751380) (lf 1022438071759241238) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321749) (lf 8191210130727875624974) (lf 6510321749) (lf 6510321749)) (node (lf 8523817057) (lf 8191147093527231856678) (lf 8523817057) (lf 8523817057))) (node (node (lf 963853893275631750) (lf 9150503894947532996662) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1556640) (lf 15234433084) (lf 1556640) (lf 1556640)) (node (lf 827491) (lf 8191147083631627206676) (lf 827491) (lf 827491)) (node (lf 3293509) (lf 107758045659196) (lf 3293509) (lf 3293509))) (node (node (lf 11476983971) (lf 136347495596110) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 84671791071244) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 82469278154774) (lf 1941675) (lf 1941675)) (lf 3506547))) (node (node (node (lf 1155205) (lf 15436128358) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 1022413881831981068) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976631447) (lf 8117243010447808053262) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 747685504979615776) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 14630469678) (lf 2214731791) (lf 2214731791)) (node (lf 855784546461073558) (lf 16845586520) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338135) (lf 5903633724897170210836) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 8191291208715307974694) (lf 3326217) (lf 3326217))) (node (node (lf 10805780631) (lf 9371909859828724056118) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 1044959921408114758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8117423157731438084116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260753) (lf 7674737351848366751806) (lf 3260753) (lf 3260753))) (node (node (lf 8412526040113556504708) (lf 1144037459110920270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 8560009903114404757516) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941677) (lf 999881586957287446) (lf 1941677) (lf 1941677)) (lf 3244417))) (node (node (node (lf 79791760605869320014184452) (lf 98967589650476) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686289) (lf 1022431474152505358) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 720654009463209998) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 8117450185926272122912) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879587985) (lf 837768491972378676) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957909034) (lf 1022408385884373028) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862871) (lf 990876590349713428) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440941) (lf 8117504237917893689392) (lf 3440941) (lf 3440941))) (node (node (lf 6241296397) (lf 1008908577555464250) (lf 6241296397) (lf 6241296397)) (node (lf 963880284776317062) (lf 639588116658765836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8781695141208057757862) (lf 855768601662570518) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 990900775847395398) (lf 3359067) (lf 3359067))) (node (node (lf 3825541159) (lf 1117018059967332436) (lf 3825541159) (lf 3825541159)) (node (lf 100949364581849158054887438) (lf 882782497342423052) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040730801) (lf 91269800362022) (lf 16040730801) (lf 16040730801)) (lf 12080685108))) (node (node (node (lf 7379454317793767374980) (lf 126455380754476) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 81370504953876) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 8191102044336818536462) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 792723700276658212) (lf 1007707) (lf 1007707))) (node (node (lf 5704687637) (lf 1116991671688134708) (lf 5704687637) (lf 5704687637)) (node (lf 69823216705591) (lf 1022438072832983078) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800609) (lf 738671706776043540) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473719) (lf 990899676335603768) (lf 3473719) (lf 3473719))) (node (node (lf 1288081174635479062) (lf 139650460008506) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 14027399367) (lf 7305577262904345001996) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 747680005542428694) (lf 136904835899593) (lf 136904835899593)) (lf 3408231)) (node (node (lf 3959791659) (lf 9150621006130030886998) (lf 3959791659) (lf 3959791659)) (node (lf 15101206673) (lf 8191237151226128269324) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 120956614574136) (lf 679987) (lf 679987)) (lf 1144026464464650316)))) (node (node (node (node (lf 1597575) (lf 14630838362) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 666610816082149390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131061) (lf 990906277566316624) (lf 8121131061) (lf 8121131061))) (node (node (lf 918828891648401540) (lf 117653516173358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 124805308432416) (lf 1499191) (lf 1499191)) (node (lf 123160135155916) (lf 8191237152325639897102) (lf 123160135155916) (lf 123160135155916)) (node (lf 25770786912) (lf 990883183661088806) (lf 25770786912) (lf 25770786912))) (node (node (lf 1253401) (lf 12214452278) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 104460249137214) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 936830091722686484) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 999907975236206652) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 1026938369496236110) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458639373) (lf 990876589812842508) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958059) (lf 855766398478565398) (lf 1958059) (lf 1958059)) (lf 3449251))) (node (node (node (lf 1105927) (lf 16643981319) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 1022425976460066828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951430) (lf 792718206342397966) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 87964957212704) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 15301640238) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220062870) (lf 1022407286104293408) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909938767) (lf 7010438369321756573716) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 96761050234928) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868939) (lf 9371954895824997842998) (lf 120409073868939) (lf 120409073868939)) (node (lf 918844288368394372) (lf 120952923586648) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 8191237155624174780436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473749) (lf 8191291221909447508030) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120682653817520134) (lf 1144050653250650190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 7231862344203410636812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 87971265478688) (lf 1957999) (lf 1957999)) (lf 1105925))) (node (node (node (lf 1384583) (lf 9150422824656682041388) (lf 1384583) (lf 1384583)) (node (lf 3691421747) (lf 1044959917650018318) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584074776) (lf 720654011610693646) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121032793) (lf 8191291205416773091360) (lf 8121032793) (lf 8121032793))) (node (node (lf 10134659219) (lf 9150422829054728552500) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 1022424878559035428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139653010940122) (lf 6493974571253223391252) (lf 139653010940122) (lf 139653010940122)) (node (lf 3457327) (lf 108856349261880) (lf 3457327) (lf 3457327))) (node (node (lf 1279072875734892556) (lf 1008908577555513402) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 1035945575395639430) (lf 7674485122781442850828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 990876590483931158) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 990906273405534288) (lf 3490139) (lf 3490139))) (node (node (lf 7046766629) (lf 16643981396) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 990868890009927692) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 999890387076890662) (lf 15638077617) (lf 15638077617)) (lf 963870384741597238))) (node (node (node (lf 11476770955) (lf 819754091852234798) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1022439171136667668) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 78069352562702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 855774093315080228) (lf 2056379) (lf 2056379))) (node (node (lf 83572884127876) (lf 9371909858729212428340) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309039) (lf 1022438073504071728) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 738671708655091732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277113) (lf 120952453791800) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 13690896460) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 693636815382560780) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 747680007421476886) (lf 893003) (lf 893003)) (lf 3359083)) (node (node (lf 12550774955) (lf 139652339056726) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 936825694213242892) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 107762474844220) (lf 2007267) (lf 2007267)) (lf 1105998)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 5903633721598635327502) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 127553684439128) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301985295) (lf 639022) (lf 5301985295) (lf 5301985295)) (node (lf 34638307581975) (lf 15234973752) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034196172) (lf 8117504219226196017166) (lf 15034196172) (lf 15034196172)) (node (lf 3514795) (lf 990883183661121574) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 1026920777310175286) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 1022431477776384068) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 882786895388966932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 122052099637308) (lf 3490125) (lf 3490125))) (node (node (lf 99517413499043) (lf 1144031961552699470) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939109294114897932) (lf 720652910220017676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056363) (lf 7674728322658879438870) (lf 2056363) (lf 2056363)) (lf 3359103))) (node (node (node (lf 581639) (lf 17046683653) (lf 581639) (lf 581639)) (node (lf 91277957943849737030778894) (lf 1022439170599796748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553853078) (lf 882790198889971726) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 936836688792485920) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 17046683694) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 124805307662368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087631) (lf 720660612706992148) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 96762929315888) (lf 3440927) (lf 3440927))) (node (node (lf 119859250946186) (lf 9150620988537844842550) (lf 119859250946186) (lf 119859250946186)) (node (lf 1026932878649892996) (lf 1022439175968505948) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 8191291198819703324692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 7674737355146901635140) (lf 3424599) (lf 3424599))) (node (node (lf 819747502366670982) (lf 1117010363385823316) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707854107422429315212) (lf 747674507984289804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 87971265708064) (lf 8523735119) (lf 8523735119)) (lf 11543830572))) (node (node (node (lf 1384581) (lf 963864884029325356) (lf 1384581) (lf 1384581)) (node (lf 3691405331) (lf 1022407285298987028) (lf 3691405331) (lf 3691405331)) (node (lf 12765696389844770185298) (lf 6493992582353198022670) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 113643491687329514818043960) (lf 8560280130087163756576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403111059) (lf 981883680853704756) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1044959919126413348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338141) (lf 7231844334202947633172) (lf 6510338141) (lf 6510338141)) (node (lf 3244337) (lf 122052099407928) (lf 3244337) (lf 3244337))) (node (node (lf 6375612439) (lf 119859250413626) (lf 6375612439) (lf 6375612439)) (node (lf 5973286983) (lf 5534689831825006821388) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 720658407778156566) (lf 15638257893) (lf 15638257893)) (lf 3490145)) (node (node (lf 11342766245) (lf 9150566962934502342742) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632502259728) (lf 990868890009960460) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723101360) (lf 855780696558911536) (lf 130857723101360) (lf 130857723101360)) (lf 12214902838))) (node (node (node (lf 13624270987) (lf 12080021550) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 1022407285433204758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 855761998687207438) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 855774093315112996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 9371954894725486215220) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 124807857881144) (lf 12819325111) (lf 12819325111)) (node (lf 123710025212113) (lf 7010510426915794632724) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 882809985133166652) (lf 3391803) (lf 3391803))) (node (node (lf 6509830169) (lf 123158993305676) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 7231799293808627335180) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 8191147084731138834454) (lf 811083) (lf 811083)) (lf 3506539)) (node (node (lf 837764100167843978) (lf 126458467762266) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430134419) (lf 8560280119092047478796) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 122056126218300) (lf 2023651) (lf 2023651)) (lf 1089620))))) (node (node (node (node (node (lf 1138821) (lf 1117010364392734806) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 126458870415456) (lf 33538393350157) (lf 33538393350157)) (node (lf 51133264076869) (lf 6124985643284297842702) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 104463940124734) (lf 1859795) (lf 1859795))) (node (node (lf 5167751181) (lf 12214255662) (lf 5167751181) (lf 5167751181)) (node (lf 99517816152213) (lf 82470016581654) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241869909) (lf 7674701296663068655630) (lf 6241869909) (lf 6241869909)) (node (lf 1148555360443678910) (lf 8117423166527531106340) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118207768879251) (lf 8264979114614571089974) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243169) (lf 138001460478012) (lf 12819243169) (lf 12819243169)) (node (lf 123709958095008) (lf 7674638249566820237332) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 999903577189630012) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 117653516222542) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 720660612170121228) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 999881586957025302) (lf 1941731) (lf 1941731)) (lf 3391859))) (node (node (node (lf 172037) (lf 15301927012) (lf 172037) (lf 172037)) (node (lf 1062944631225090188) (lf 1022405085738827788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215052822) (lf 7010438366023221690382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523817079) (lf 738678303845810208) (lf 8523817079) (lf 8523817079))) (node (node (lf 9597698182) (lf 1117010363385823278) (lf 9597698182) (lf 9597698182)) (node (lf 105015642742935) (lf 124807724351556) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 8560280120191559106574) (lf 6510338139) (lf 6510338139)) (node (lf 3227913) (lf 8117423167627042734118) (lf 3227913) (lf 3227913))) (node (node (lf 5972959257) (lf 8265105215404137693238) (lf 5972959257) (lf 5972959257)) (node (lf 55531042054213) (lf 124807858028614) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081112293) (lf 1044916484390223892) (lf 134706081112293) (lf 134706081112293)) (node (lf 3490127) (lf 882809986475393086) (lf 3490127) (lf 3490127))) (node (node (lf 6641602578041397330052) (lf 1144034160575987790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301381) (lf 720652912099065868) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 8117504223624242528278) (lf 7315497005) (lf 7315497005)) (lf 3506559))) (node (node (node (lf 335897) (lf 94563637510188) (lf 335897) (lf 335897)) (node (lf 11879686313) (lf 1022413881966198798) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769431) (lf 1044919785475604494) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 8117423164328507850784) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715085) (lf 9150404814656219037748) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751533025091634) (lf 1022438072430329888) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523604047) (lf 855768601528352788) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 8117450194722365145136) (lf 3309861) (lf 3309861))) (node (node (lf 6241394701) (lf 9150503897146556252218) (lf 6241394701) (lf 6241394701)) (node (lf 98531217821732469624815622) (lf 5903597691702104670220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 792718206879268886) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 990899676335767620) (lf 3227993) (lf 3227993))) (node (node (lf 1384489) (lf 1035951066443415636) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 8117360102938608271372) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 990882088310505508) (lf 17114718439) (lf 17114718439)) (lf 1105966))) (node (node (node (lf 1384601) (lf 119858310889516) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 1022421578950361108) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350219) (lf 7010510423617259749390) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712122600) (lf 792723698129174564) (lf 16712122600) (lf 16712122600))) (node (node (lf 7748434236364146507923) (lf 1144013269854961716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1022424878693253158) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8560009907512451268628) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 999903577189630008) (lf 3506485) (lf 3506485))) (node (node (lf 6375530511) (lf 126456320278586) (lf 6375530511) (lf 6375530511)) (node (lf 7047094345) (lf 666609714691473420) (lf 7047094345) (lf 7047094345)) (node (lf 16712016101) (lf 6125057705276382412822) (lf 16712016101) (lf 16712016101)) (lf 3457381)) (node (node (lf 15637815465) (lf 9371954913417183887446) (lf 15637815465) (lf 15637815465)) (node (lf 123709085556881) (lf 8191210129628363997196) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 104463939911736) (lf 974899) (lf 974899)) (lf 13690830853)))) (node (node (node (node (lf 1138823) (lf 14630469637) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 126459138850916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 7010429358823966933006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 990899680496549956) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 1144016568389681198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098977826827436180) (lf 1130524462816133142) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321741) (lf 7305793436785970806798) (lf 6510321741) (lf 6510321741)) (node (lf 25770836088) (lf 91263492096038) (lf 25770836088) (lf 25770836088))) (node (node (lf 7896026202252887867526) (lf 112162400469046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12752126112) (lf 124809334456380) (lf 12752126112) (lf 12752126112)) (node (lf 843875) (lf 81367887446036) (lf 843875) (lf 843875)) (node (lf 3342661) (lf 990899676335603772) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 688206) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140421) (lf 855768600991481868) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 990874387568099350) (lf 1958115) (lf 1958115)) (lf 3539315))) (node (node (node (lf 1220741) (lf 15436144742) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 124803965452300) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653068487) (lf 8191029986742780477454) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 8191102054232423186464) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 1144034160575987758) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974220161190) (lf 124809334964316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701903) (lf 6124994653782087483412) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 990883183661350950) (lf 3195149) (lf 3195149))) (node (node (lf 10805780629) (lf 119858981978166) (lf 10805780629) (lf 10805780629)) (node (lf 97926681115941660810297348) (lf 124808529117264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 8191210134026410508308) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342673) (lf 891817185730150462) (lf 3342673) (lf 3342673))) (node (node (lf 8412526040113757855876) (lf 15301640270) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121509793800333) (lf 6125057699778824273932) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 8191345243114743496726) (lf 15906676941) (lf 15906676941)) (lf 3277185))) (node (node (node (lf 1106053) (lf 9371756731943835041836) (lf 1106053) (lf 1106053)) (node (lf 1450153) (lf 124804099932174) (lf 1450153) (lf 1450153)) (node (lf 103972048137830297584173128) (lf 720654009731645454) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9372063017957162926262) (lf 8117459193125526880288) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14027071633) (lf 837768492375031860) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276699) (lf 747687706351681572) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 999883789604470804) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457325) (lf 990888681219489840) (lf 3457325) (lf 3457325))) (node (node (lf 6241624085) (lf 1116994970222968890) (lf 6241624085) (lf 6241624085)) (node (lf 1035937878814244998) (lf 639588116927201292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 882790199426842646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 999907975236354118) (lf 3391835) (lf 3391835))) (node (node (lf 7046766631) (lf 15301640276) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 891789696731381772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906709713) (lf 855775199000772646) (lf 15906709713) (lf 15906709713)) (lf 12080701492))) (node (node (node (lf 1006739467) (lf 136350985551916) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 124804502585364) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 792711603769704462) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007675) (lf 8117360116132747804708) (lf 1007675) (lf 1007675))) (node (node (lf 83418980840614172431630340) (lf 12080283700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228341807) (lf 1044959919260631078) (lf 4228341807) (lf 4228341807)) (node (lf 6510321745) (lf 7010501419716539875348) (lf 6510321745) (lf 6510321745)) (node (lf 3522871) (lf 990900775847247928) (lf 3522871) (lf 3522871))) (node (node (lf 1288081174635479054) (lf 13690847308) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 15638012103) (lf 8117234002149041668108) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 7010510428015306260502) (lf 16712016073) (lf 16712016073)) (lf 3424615)) (node (node (lf 3959808043) (lf 126458199326806) (lf 3959808043) (lf 3959808043)) (node (lf 1008921229187940496) (lf 7674737324360576057356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395718072385586) (lf 122056126218296) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 638981)))) (node (node (node (node (lf 1204363) (lf 1026943869403299936) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 8117234003248553295886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 999913476821074000) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 119852807864366) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 137999447965728) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034196186) (lf 891790797451083790) (lf 15034196186) (lf 15034196186)) (node (lf 3162371) (lf 855775192826740774) (lf 3162371) (lf 3162371))) (node (node (lf 1677910037) (lf 1144014369366589494) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 124807321157694) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 81369766494228) (lf 1859779) (lf 1859779)) (node (lf 3375437) (lf 114355115524156) (lf 3375437) (lf 3375437))) (node (node (lf 88253503491431971867082756) (lf 1035945568885194830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114947140) (lf 999883789067599884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859787) (lf 8117423158830949711894) (lf 1859787) (lf 1859787)) (lf 3187075))) (node (node (node (lf 122887) (lf 16644104312) (lf 122887) (lf 122887)) (node (lf 91277957880799342247591950) (lf 1022431474018287628) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 999917328870719638) (lf 84671925256206) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 87966836260896) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 15435874350) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 1022408385615937568) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 675621313871790100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 990888681219227696) (lf 3490077) (lf 3490077))) (node (node (lf 102264984453258) (lf 8486529194683838267446) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412634141899923931268) (lf 124809334456408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 8117459186528457113620) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 990896377800884286) (lf 3490133) (lf 3490133))) (node (node (lf 100616656707747) (lf 17046683726) (lf 100616656707747) (lf 100616656707747)) (node (lf 8117504253868195217548) (lf 7674584201973245181964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 855771900465889312) (lf 8523735143) (lf 8523735143)) (lf 1116987273641295879))) (node (node (node (lf 1646727) (lf 102266124582956) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 1022399588717477908) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297449857048) (lf 8117288046444081840142) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121032761) (lf 990879885126467616) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 1022425978070679588) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139653010940118) (lf 720657307998093332) (lf 139653010940118) (lf 139653010940118)) (node (lf 3506479) (lf 114354578489400) (lf 3506479) (lf 3506479))) (node (node (lf 1279072875734794252) (lf 12482936890) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1646665) (lf 639588118806249484) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 999883789738688534) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539291) (lf 999913472794493008) (lf 3539291) (lf 3539291))) (node (node (lf 3825606697) (lf 1144050653250650196) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412365) (lf 855760899175579660) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723298000) (lf 1044926383350677542) (lf 130857723298000) (lf 130857723298000)) (lf 1035927978913873974))) (node (node (node (lf 13624254603) (lf 837768490630152238) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1044959918052671508) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 855761998687174670) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089087) (lf 936838887815708708) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 119858847760436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216672815) (lf 15234203704) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 8117306064141126238228) (lf 6510288929) (lf 6510288929)) (node (lf 3309881) (lf 122052099637304) (lf 3309881) (lf 3309881))) (node (node (lf 270361) (lf 9150548943038434689100) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 5903633720499123699724) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 8117315072439892623382) (lf 892971) (lf 892971)) (lf 3391851)) (node (node (lf 11611234443) (lf 123159932829786) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 8117504218126684389388) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 114359544709180) (lf 2007251) (lf 2007251)) (lf 117656670355540)))) (node (node (node (node (lf 1597587) (lf 1035953267681312868) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 1022395190134030348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 6124994650483552600078) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 999920073890840668) (lf 16712114357) (lf 16712114357))) (node (node (lf 79174434898054) (lf 139646433083438) (lf 79174434898054) (lf 79174434898054)) (node (lf 93696104730989123407855654) (lf 16845586488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 990869989521817614) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 999890383050080294) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 1035927976699134006) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 124807723810884) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 936830091722719252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359055) (lf 127550328864828) (lf 3359055) (lf 3359055))) (node (node (lf 125905692565667) (lf 1008926169741606990) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 7010483400919983849484) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 8117450180428713984022) (lf 1663147) (lf 1663147)) (lf 3383707))) (node (node (node (lf 1171591) (lf 17046741118) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 1044959917515800588) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 936833394418515982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 87966836293664) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 819754093462863924) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 1022424878290599968) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604059) (lf 738675011216506900) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 990888681219260464) (lf 3473695) (lf 3473695))) (node (node (lf 2214764557) (lf 126456051843126) (lf 2214764557) (lf 2214764557)) (node (lf 1630279) (lf 1044959922884509788) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 990873288056700948) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473751) (lf 8117459212916736180292) (lf 3473751) (lf 3473751))) (node (node (lf 1035920284480454790) (lf 14362001492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 792710504258076684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 990879889287249952) (lf 8523735087) (lf 8523735087)) (lf 1144008872278605868))) (node (node (node (lf 1646725) (lf 1116987273641623596) (lf 1646725) (lf 1646725)) (node (lf 3959840787) (lf 747678908648046612) (lf 3959840787) (lf 3959840787)) (node (lf 12765696389844770185290) (lf 738668408241160206) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 136905708437736) (lf 747687702123823140) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013723795) (lf 1008905279020580916) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 1022413883576811558) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018385) (lf 7305631310497920057364) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260721) (lf 127550328635448) (lf 3260721) (lf 3260721))) (node (node (lf 4228128783) (lf 123157785346106) (lf 4228128783) (lf 4228128783)) (node (lf 5436416069) (lf 693635715870916620) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 7010483406417541988374) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 11879653543) (lf 119861129461846) (lf 11879653543) (lf 11879653543)) (node (lf 12396644407632368042000) (lf 999876089398919180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857454665904) (lf 990888685380272176) (lf 130857454665904) (lf 130857454665904)) (lf 12214255623))) (node (node (node (lf 11476885643) (lf 100060793061422) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1022408384944848918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555817045) (lf 936826793187835918) (lf 53332555817045) (lf 53332555817045)) (node (lf 140204310388927) (lf 936838887815741476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691192343) (lf 126455917625396) (lf 3691192343) (lf 3691192343)) (node (lf 17114325179) (lf 15234433080) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 747678907909849108) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440955) (lf 891817184522125372) (lf 3440955) (lf 3440955))) (node (node (lf 15100813465) (lf 125358016593996) (lf 15100813465) (lf 15100813465)) (node (lf 6107521035) (lf 7674521151578461880332) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 82467399073814) (lf 811051) (lf 811051)) (lf 3539307)) (node (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 5534689832924518449166) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 127553684439100) (lf 2023635) (lf 2023635)) (lf 1106004))))) (node (node (node (node (node (lf 1204357) (lf 14362001413) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 136354475212896) (lf 59927477755949) (lf 59927477755949)) (node (lf 51133264076821) (lf 6493920524759159963662) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 990896381961666622) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 102259816349742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517749035156) (lf 124804636803094) (lf 99517749035156) (lf 99517749035156)) (node (lf 6241869901) (lf 855762000432054286) (lf 6241869901) (lf 6241869901)) (node (lf 1148555360443547838) (lf 882795692824231972) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 118209782161559) (lf 9150422830154240180278) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752126112) (lf 124807723647036) (lf 12752126112) (lf 12752126112)) (node (lf 123709957996704) (lf 792714904183635988) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 1044939574134423612) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 123151745450062) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 792718206208180236) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 855766396733718550) (lf 2056429) (lf 2056429)) (lf 3424627))) (node (node (node (lf 303109) (lf 1144039658604183652) (lf 303109) (lf 303109)) (node (lf 1062946280693858444) (lf 1022407284762116108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038389123694614) (lf 7305586271203111387150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 747685502832132128) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 14362001454) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 124808529657936) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001999) (lf 8560289127390813863950) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 8191210143922015158310) (lf 3260681) (lf 3260681))) (node (node (lf 5973155865) (lf 9150548930943806783542) (lf 5973155865) (lf 5973155865)) (node (lf 55531042086981) (lf 1022438074980466758) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 7231979442191768993812) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539279) (lf 8117450202418946539582) (lf 3539279) (lf 3539279))) (node (node (lf 8412490009117514285188) (lf 1035951066443415630) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 8117288045344570212364) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 8191291199919214952470) (lf 1941733) (lf 1941733)) (lf 3539327))) (node (node (node (lf 598041) (lf 11543101484) (lf 598041) (lf 598041)) (node (lf 11879686289) (lf 1022424877082640398) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 6125039686479826386958) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 8191210140623480274976) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 100067638165556) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751533025091626) (lf 1022439171941974048) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 123710025195735) (lf 936833394821169172) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 8191237171017337569328) (lf 3162407) (lf 3162407))) (node (node (lf 6241624097) (lf 112162668904506) (lf 6241624097) (lf 6241624097)) (node (lf 127008023060679) (lf 6051171644292049518604) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 84672462127126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277145) (lf 8560280149878373056580) (lf 3277145) (lf 3277145))) (node (node (lf 2751782949) (lf 15033172052) (lf 2751782949) (lf 2751782949)) (node (lf 52232104501263) (lf 8191147079233580695564) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040927441) (lf 999889287565262884) (lf 16040927441) (lf 16040927441)) (lf 819754097153851444))) (node (node (node (lf 1646745) (lf 123156845821996) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 1022424877485293588) (lf 12550856883) (lf 12550856883)) (node (lf 122610379350171) (lf 7305658328797149446158) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712106216) (lf 792723698397610020) (lf 16712106216) (lf 16712106216))) (node (node (lf 1220629) (lf 963869282075836468) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 1022425978204897318) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 6125057704176870785044) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 936856480001851448) (lf 3408183) (lf 3408183))) (node (node (lf 6375858199) (lf 136351925076026) (lf 6375858199) (lf 6375858199)) (node (lf 7047159881) (lf 7010429357724455305228) (lf 7047159881) (lf 7047159881)) (node (lf 15638241481) (lf 738672806287671318) (lf 15638241481) (lf 15638241481)) (lf 3506533)) (node (node (lf 1400875) (lf 9150611998930776129622) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 7674728317161321299980) (lf 14027432081) (lf 14027432081)) (node (lf 1007699) (lf 114359544709176) (lf 1007699) (lf 1007699)) (lf 13691297868)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 136354743648356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 7305577264003856629774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131109) (lf 990900780008177734) (lf 8121131109) (lf 8121131109))) (node (node (lf 918813498284261508) (lf 13690830894) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098977826827436180) (lf 1022439171270885398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820749) (lf 7674728318260832927758) (lf 6241820749) (lf 6241820749)) (node (lf 25770836064) (lf 855775192826708006) (lf 25770836064) (lf 25770836064))) (node (node (lf 963870386017198214) (lf 963870381587415094) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12752126112) (lf 124809468690492) (lf 12752126112) (lf 12752126112)) (node (lf 811075) (lf 855765297222058004) (lf 811075) (lf 811075)) (node (lf 3162439) (lf 999906875724562492) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 139646433132622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 936833394284298252) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 999881586957058070) (lf 2056431) (lf 2056431)) (lf 3252619))) (node (node (node (lf 1351813) (lf 16643981317) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 124803965485068) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976533143) (lf 720660612304338958) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7674638256163890004000) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 15033172014) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974220161174) (lf 138003474497628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338127) (lf 675621311724306452) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 999890383050309670) (lf 3195157) (lf 3195157))) (node (node (lf 87971199107220) (lf 9371927874227233570870) (lf 87971199107220) (lf 87971199107220)) (node (lf 125907840311491) (lf 1022438075651555408) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 8560145015501272629268) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375445) (lf 8191246185913173721150) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 15435874382) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 738667308729532428) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 792721505682587680) (lf 15906676909) (lf 15906676909)) (lf 3309953))) (node (node (node (lf 1187975) (lf 6863008545114027376684) (lf 1187975) (lf 1187975)) (node (lf 1450129) (lf 1022438071222370318) (lf 1450129) (lf 1450129)) (node (lf 103971162662587912732344344) (lf 7010483402019495477262) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 936836689329520672) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 7896044232040197341236) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 124805576065060) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269373654) (lf 6051252713483388846100) (lf 123160269373654) (lf 123160269373654)) (node (lf 3408175) (lf 104457765879864) (lf 3408175) (lf 3408175))) (node (node (lf 6241624077) (lf 12482887738) (lf 6241624077) (lf 6241624077)) (node (lf 8486466154191170060422) (lf 7010402336126691033100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 936833394955386902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 1044943972181147718) (lf 3440987) (lf 3440987))) (node (node (lf 3288670245) (lf 15435874388) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929432590) (lf 936825693676175372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906709681) (lf 91269800591398) (lf 15906709681) (lf 15906709681)) (lf 100064618463286))) (node (node (node (lf 9597722763) (lf 9372062976718496792620) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 81372115566612) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 8117360104038119899150) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 8191147092427720228900) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 9150548929844295155764) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216705583) (lf 124806381371440) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321697) (lf 7231862348601457147924) (lf 6510321697) (lf 6510321697)) (node (lf 3211577) (lf 990906273405468728) (lf 3211577) (lf 3211577))) (node (node (lf 10551960982613844475918) (lf 1026932871938080844) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 14027399365) (lf 8191020978444014092300) (lf 14027399365) (lf 14027399365)) (node (lf 16712016041) (lf 7305658333195195957270) (lf 16712016041) (lf 16712016041)) (lf 3457383)) (node (node (lf 3959775267) (lf 136353804124246) (lf 3959775267) (lf 3959775267)) (node (lf 1728595) (lf 891789697939456012) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 127553684439096) (lf 2023669) (lf 2023669)) (lf 1089614)))) (node (node (node (node (lf 1335435) (lf 1035951068658057312) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 9372063008604333998182) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 8191020979543525720078) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 120956614574168) (lf 7852564533) (lf 7852564533))) (node (node (lf 3154255887) (lf 123151745400878) (lf 3154255887) (lf 3154255887)) (node (lf 34638441930775) (lf 124805711085606) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160135155916) (lf 8117459183229922230286) (lf 123160135155916) (lf 123160135155916)) (node (lf 3416479) (lf 936839987327369254) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 963870381587464246) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 990896378270679102) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 990873288056438804) (lf 1859747) (lf 1859747)) (node (lf 3440973) (lf 990906273405468732) (lf 3440973) (lf 3440973))) (node (node (lf 88255274378863047984037892) (lf 1117010363385823310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 6493974566855176880140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 8191210135125922136086) (lf 1859755) (lf 1859755)) (lf 3219847))) (node (node (node (lf 188423) (lf 1144050653250650119) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169870) (lf 124803965714444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108007568553951382) (lf 84671925288974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 999887084515164192) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 16643981358) (lf 3288604689) (lf 3288604689)) (node (lf 31339772813337) (lf 1022413883174158368) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376087639) (lf 8117243013746342936596) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 855780690384879664) (lf 3522845) (lf 3522845))) (node (node (lf 119857170497674) (lf 9150611981338590085174) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026930679425286276) (lf 124809468690520) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 8191246162823429537812) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 999903577189843006) (lf 3359063) (lf 3359063))) (node (node (lf 127005875314855) (lf 1026938369496236116) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707800064226900869260) (lf 738667310608580620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 882793498230161440) (lf 7449927759) (lf 7449927759)) (lf 11543085061))) (node (node (node (lf 1187973) (lf 112161729380396) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 124804905730068) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 8191075022739054264334) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 999887084515426336) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013707411) (lf 9150503893848021368884) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 124805576327204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139652943790294) (lf 720657308266528788) (lf 139652943790294) (lf 139652943790294)) (node (lf 3522863) (lf 5906071608) (lf 3522863) (lf 3522863))) (node (node (lf 2214780943) (lf 9150548933142830039098) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 8117206980551277395980) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 6493974572352735019030) (lf 66527500738633) (lf 66527500738633)) (node (lf 3318163) (lf 999920069864292440) (lf 3318163) (lf 3318163))) (node (node (lf 7046832169) (lf 17046683732) (lf 7046832169) (lf 7046832169)) (node (lf 53331750412361) (lf 936825693676208140) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857723297968) (lf 96767358468144) (lf 130857723297968) (lf 130857723297968)) (lf 1116992772072472630))) (node (node (node (lf 10403045515) (lf 98961684070446) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 124804905746454) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 990869989521555470) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800639) (lf 90165859516452) (lf 8523800639) (lf 8523800639))) (node (node (lf 98966046916740) (lf 9371927873127721943092) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341879) (lf 124807320944696) (lf 8523341879) (lf 8523341879)) (node (lf 6510223393) (lf 747678905762365460) (lf 6510223393) (lf 6510223393)) (node (lf 3326265) (lf 999920069864292408) (lf 3326265) (lf 3326265))) (node (node (lf 270353) (lf 117661435084876) (lf 270353) (lf 270353)) (node (lf 5302231115) (lf 675616913946230796) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 792716001816215574) (lf 909387) (lf 909387)) (lf 3441003)) (node (node (lf 12550758563) (lf 9371954915616207143002) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 999876089399148556) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 10335486012) (lf 2007219) (lf 2007219)) (lf 123154362794068)))) (node (node (node (node (lf 1597603) (lf 15301640197) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 1022398488668962828) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 6493929531958414721038) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 1044956070164627548) (lf 16443547829) (lf 16443547829))) (node (node (lf 79174434898054) (lf 117653516222510) (lf 79174434898054) (lf 79174434898054)) (node (lf 93696104730989123407757334) (lf 15234973756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332690034775) (lf 999877188910776334) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 1044926379994873894) (lf 3383707) (lf 3383707))) (node (node (lf 3825410069) (lf 1116992771199762486) (lf 3825410069) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 1022438074846249028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 81369766526996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408207) (lf 999920069864292412) (lf 3408207) (lf 3408207))) (node (node (lf 125906229436579) (lf 1035947767908483150) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082829) (lf 7231844329804901122060) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 891795195497594902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408255))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 1022405085873045518) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 84671925518350) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 990879885126238240) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715087) (lf 819754093865517108) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 1022425977802244128) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 792718206745051156) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490079) (lf 999895880608219184) (lf 3490079) (lf 3490079))) (node (node (lf 4093911061) (lf 136351656640566) (lf 4093911061) (lf 4093911061)) (node (lf 56630151028807) (lf 1044959923018727518) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 999880487445659668) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490135) (lf 8191246189211708604484) (lf 3490135) (lf 3490135))) (node (node (lf 8486322021408760414342) (lf 1144031961552699476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 52232238784583) (lf 7010555458514021908492) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 999887088542007328) (lf 7449731119) (lf 7449731119)) (lf 376837))) (node (node (node (lf 1253521) (lf 11543412780) (lf 1253521) (lf 1253521)) (node (lf 12282405043) (lf 1022408384810631188) (lf 12282405043) (lf 12282405043)) (node (lf 12765696388745191374922) (lf 6494001589552452780046) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905708437736) (lf 7231871364596804927524) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161207443) (lf 1035926877187457076) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 124805710282790) (lf 4094124085) (lf 4094124085)) (node (lf 6510338137) (lf 720657310145576980) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 936853181466918968) (lf 3309873) (lf 3309873))) (node (node (lf 6375612431) (lf 9371954898024021098554) (lf 6375612431) (lf 6375612431)) (node (lf 5973286981) (lf 5903624713299868942348) (lf 5973286981) (lf 5973286981)) (node (lf 16712016103) (lf 720658409657204758) (lf 16712016103) (lf 16712016103)) (lf 3375461)) (node (node (lf 15637749927) (lf 9371927891819419615318) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556937) (lf 1044912086343712780) (lf 123709085556937) (lf 123709085556937)) (node (lf 129757943038128) (lf 999895884635029552) (lf 129757943038128) (lf 129757943038128)) (lf 12214919222))) (node (node (node (lf 13624369291) (lf 963870381587218478) (lf 13624369291) (lf 13624369291)) (node (lf 93091568007182266614972436) (lf 124804636540950) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555817037) (lf 990869989521588238) (lf 53332555817037) (lf 53332555817037)) (node (lf 140204310257855) (lf 90165859549220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5838675991) (lf 136351522422836) (lf 5838675991) (lf 5838675991)) (node (lf 17114325175) (lf 124809334456376) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 8117315071340380995604) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 936853181466918972) (lf 3473723) (lf 3473723))) (node (node (lf 15100813457) (lf 126457528238156) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 675616915825278988) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 855766396733685782) (lf 614443) (lf 614443)) (lf 3285391)) (node (node (lf 24741897609229) (lf 9372063002007264231514) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 693635716005134350) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 882809990904578110) (lf 2023603) (lf 2023603)) (lf 1008923973335646294))))) (node (node (node (node (node (lf 1335429) (lf 14362386518) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 139653010145376) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972254741) (lf 666610813934665742) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 999903581216423998) (lf 1728691) (lf 1728691))) (node (node (lf 112709673787531) (lf 1116994970222805038) (lf 112709673787531) (lf 112709673787531)) (node (lf 134152566751396) (lf 990874388038123542) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332555767885) (lf 8117423154432903200782) (lf 53332555767885) (lf 53332555767885)) (node (lf 1148555359906676926) (lf 792724797909237798) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 819738705199775878) (lf 102266795671606) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1556656) (lf 107760394469436) (lf 1556656) (lf 1556656)) (node (lf 123709823778976) (lf 8117360107336654782484) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260741) (lf 936856480001851452) (lf 3260741) (lf 3260741))) (node (node (lf 12013838499) (lf 126450682986574) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 84671791038476) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941707) (lf 891795194289553430) (lf 1941707) (lf 1941707)) (lf 3473779))) (node (node (node (lf 565253) (lf 15435874309) (lf 565253) (lf 565253)) (node (lf 34637904994347) (lf 1022408384273760268) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609976631495) (lf 675618015336906766) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 747685503100567584) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 1144031961552699438) (lf 1140973581) (lf 1140973581)) (node (lf 135802505322647) (lf 10335576152) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 693636815919431700) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 8560145025396877279270) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 117659958689846) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 1022439174492110918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644005) (lf 855765298966937620) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244369) (lf 8191237178713918963774) (lf 3244369) (lf 3244369))) (node (node (lf 8412526037914533249156) (lf 15033172046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301325) (lf 8191075021639542636556) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 990874387568328726) (lf 1941709) (lf 1941709)) (lf 3211649))) (node (node (node (lf 598057) (lf 8264952087519248678956) (lf 598057) (lf 598057)) (node (lf 1450157) (lf 1022425976594284558) (lf 1450157) (lf 1450157)) (node (lf 53332287332425) (lf 6493974567954688507918) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 882793493800976416) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 9371765743541136310324) (lf 14026940557) (lf 14026940557)) (node (lf 11585104750433446281258) (lf 1044959918857977888) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140202833862875) (lf 84672328171540) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 8117459201921619902512) (lf 3309863) (lf 3309863))) (node (node (lf 4093812749) (lf 963872580610670650) (lf 4093812749) (lf 4093812749)) (node (lf 127008023044291) (lf 6493893502061884063756) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 84672462159894) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293529) (lf 8117504250012521594950) (lf 3293529) (lf 3293529))) (node (node (lf 3288670247) (lf 1144037459110920276) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 76969840934924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927409) (lf 91269800329254) (lf 16040927409) (lf 16040927409)) (lf 12080021509))) (node (node (node (lf 1646761) (lf 125355869110316) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 1022425976996937748) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439131) (lf 747675609374965774) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040507) (lf 7010555471708161441828) (lf 1040507) (lf 1040507))) (node (node (lf 5704458261) (lf 1008905279020630068) (lf 5704458261) (lf 5704458261)) (node (lf 4228341815) (lf 124805710544934) (lf 4228341815) (lf 4228341815)) (node (lf 6510321753) (lf 6493992585651732906004) (lf 6510321753) (lf 6510321753)) (node (lf 3424567) (lf 107758045659192) (lf 3424567) (lf 3424567))) (node (node (lf 6375858191) (lf 9372062984415078187066) (lf 6375858191) (lf 6375858191)) (node (lf 13490512069) (lf 7231790286609372577804) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 747680005273993238) (lf 15638241449) (lf 15638241449)) (lf 3359079)) (node (node (lf 3154485291) (lf 125358687682646) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 882782498684698636) (lf 15101206729) (lf 15101206729)) (node (lf 811059) (lf 10335486008) (lf 811059) (lf 811059)) (lf 13691314252)))) (node (node (node (node (lf 1335431) (lf 14630469639) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 9372063007504822370404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974708232082422267924) (lf 7674512145478718750734) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 114359544774736) (lf 8121131093) (lf 8121131093))) (node (node (lf 918828891447050372) (lf 5637783598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134152566636692) (lf 1044959918186889238) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709890977997) (lf 8117450176030667472910) (lf 123709890977997) (lf 123709890977997)) (node (lf 211114689232992) (lf 936839987327336486) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 963870385950048390) (lf 1008906378532208694) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441952) (lf 1022424880303865918) (lf 1441952) (lf 1441952)) (node (lf 1876195) (lf 882786895388934164) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 108857557303356) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 1008923970718318670) (lf 1351717) (lf 1351717)) (node (lf 51132727140365) (lf 84671791300620) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958091) (lf 7674701301061115166742) (lf 1958091) (lf 1958091)) (lf 3424633))) (node (node (node (lf 1613957) (lf 16644087928) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1022424876948422668) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653068439) (lf 747682210068611086) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 8191147090228696973344) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 1144037459110920238) (lf 2214731789) (lf 2214731789)) (node (lf 1107986125593821334) (lf 127558583795816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 675621311992741908) (lf 8523620447) (lf 8523620447)) (node (lf 3227925) (lf 8191345251910836518950) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840344261) (lf 1022439175163199568) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 7674728321559367811092) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424597) (lf 8117504245614475083838) (lf 3424597) (lf 3424597))) (node (node (lf 56628540203047) (lf 16643981390) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629901) (lf 7010501415318493364236) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 87971265445920) (lf 15906480301) (lf 15906480301)) (lf 3342721))) (node (node (node (lf 1253511) (lf 100067101294636) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 1022439170734014478) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584173080) (lf 7674566188674247294990) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8121147481) (lf 8117504229121800667168) (lf 8121147481) (lf 8121147481))) (node (node (lf 1543675923) (lf 8264979113515059462196) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 124805576097828) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479638) (lf 6125039689778361270292) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3440943) (lf 107756703416376) (lf 3440943) (lf 3440943))) (node (node (lf 1279072875734892564) (lf 1144016568389845050) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 1035945575462789254) (lf 7231763265011608305676) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 84672462389270) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 8560280150977884684358) (lf 3473755) (lf 3473755))) (node (node (lf 3825541157) (lf 1144040757645852756) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 76971719983116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906513073) (lf 990883187822133286) (lf 15906513073) (lf 15906513073)) (lf 100064484294710))) (node (node (node (lf 10403029131) (lf 139649520484396) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 1022438071625023508) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 8191147080333092323342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 90163980468260) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 117659824472116) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341883) (lf 1022431476434206768) (lf 8523341883) (lf 8523341883)) (node (lf 6510288977) (lf 7674584206371291693076) (lf 6510288977) (lf 6510288977)) (node (lf 3227961) (lf 999913472794427448) (lf 3227961) (lf 3227961))) (node (node (lf 1288081174635397134) (lf 1117004865827668044) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 15638012101) (lf 8559955859918876213260) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 7674593214670058078230) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539303)) (node (node (lf 11611234467) (lf 9372062999808240975958) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 8117459182130410602508) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 104463939911740) (lf 2056437) (lf 2056437)) (lf 638983)))) (node (node (node (node (lf 1597579) (lf 15033475168) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 139653412798566) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 693636815516778510) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 122056126218328) (lf 7852433461) (lf 7852433461))) (node (node (lf 5301739535) (lf 136347495546926) (lf 5301739535) (lf 5301739535)) (node (lf 31339772698647) (lf 124806382174256) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832845004) (lf 936826793724870670) (lf 14832845004) (lf 14832845004)) (node (lf 3449251) (lf 91265371176998) (lf 3449251) (lf 3449251))) (node (node (lf 3825410071) (lf 1008906378532257846) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 1022425980218163268) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 855765297222090772) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 120952453791804) (lf 3457357) (lf 3457357))) (node (node (lf 88255274414891845003001860) (lf 14362001486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939107644646129676) (lf 720652909951582220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056395) (lf 8560145016600784257046) (lf 2056395) (lf 2056395)) (lf 3416479))) (node (node (node (lf 319495) (lf 1144050653854679160) (lf 319495) (lf 319495)) (node (lf 91277957943850287122137102) (lf 1022438071088152588) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108003719927611542) (lf 855768601125699598) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114800375) (lf 855771894291857440) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 1144050653250650158) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136309) (lf 124805307629600) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451407) (lf 8191029990041315360788) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408159) (lf 936845484885508144) (lf 3408159) (lf 3408159))) (node (node (lf 119859250946194) (lf 125356540198966) (lf 119859250946194) (lf 119859250946194)) (node (lf 1026932878448541828) (lf 127558583386200) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 8117504222524730900500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 8191345265104976052286) (lf 3408215) (lf 3408215))) (node (node (lf 127005875298467) (lf 1035945568885194836) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132620) (lf 8191093036038052151308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 936836693758705696) (lf 7449927727) (lf 7449927727)) (lf 11543814188))) (node (node (node (lf 1253509) (lf 11543363628) (lf 1253509) (lf 1253509)) (node (lf 3691405347) (lf 1022405086275698708) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961290) (lf 6125057700878335901710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 8191345248612301635616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 963869282075787316) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1022438072698765348) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 7010483405318030360596) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 120952453562424) (lf 3211569) (lf 3211569))) (node (node (lf 4228128791) (lf 117660227125306) (lf 4228128791) (lf 4228128791)) (node (lf 5436416071) (lf 8190993956846249820172) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 720658407509721110) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473761) (lf 1044957166320730200) (lf 3473761) (lf 3473761))) (node (node (lf 7046897705) (lf 8265123247394833252438) (lf 7046897705) (lf 7046897705)) (node (lf 101553310987325458780586000) (lf 76971720015884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1071986469257216176) (lf 96767358500912) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 12214255621))) (node (node (node (lf 11476787339) (lf 1116991671687872558) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 1022405086409916438) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 999877188910514190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523604031) (lf 990882084149461028) (lf 8523604031) (lf 8523604031))) (node (node (lf 98966248267908) (lf 123157382692916) (lf 98966248267908) (lf 98966248267908)) (node (lf 8523341871) (lf 124807723647032) (lf 8523341871) (lf 8523341871)) (node (lf 106389051217826615441096736) (lf 747678906030800916) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359035) (lf 1044957166320730168) (lf 3359035) (lf 3359035))) (node (node (lf 794657) (lf 119860458373196) (lf 794657) (lf 794657)) (node (lf 6107537483) (lf 7010438364923710062604) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 8117360108436166410262) (lf 909355) (lf 909355)) (lf 3457387)) (node (node (lf 12550758539) (lf 125358956118106) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 8191345237617185357836) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 120956614574140) (lf 2056439) (lf 2056439)) (lf 688133)))) (node (node (node (node (lf 7158066364012550996100) (lf 15301910628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1022399588180606988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 675618013189423118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136355885383860) (lf 6125057710773940551712) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 79174434898054) (lf 136347495596078) (lf 79174434898054) (lf 79174434898054)) (node (lf 93696104730988573316399126) (lf 16845586492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034767) (lf 1044913185855569934) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 7674701309857208188966) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 12214501430) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 1044959921273897028) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 990873288056471572) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440975) (lf 1044956066809086012) (lf 3440975) (lf 3440975))) (node (node (lf 99517413531813) (lf 1117012562409111630) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 7305631306099873546252) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 8117459187627968741398) (lf 7315693645) (lf 7315693645)) (lf 3441023))) (node (node (node (lf 1368199) (lf 810742494416715820) (lf 1368199) (lf 1368199)) (node (lf 1369121227842846736) (lf 1022407284896333838) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106603593) (lf 990876589947060238) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 999887084515196960) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 7896026217641687826484) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 1022431475360464928) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 84672327909396) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 8191210149419573297200) (lf 3522847) (lf 3522847))) (node (node (lf 6241394709) (lf 9372062982216054931510) (lf 6241394709) (lf 6241394709)) (node (lf 56630687948871) (lf 5460875833932270125068) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 8191345242015231868948) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539287) (lf 8117504248913009967172) (lf 3539287) (lf 3539287))) (node (node (lf 1035927981128999046) (lf 14630469716) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535523106831) (lf 7674638245168773726220) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958119) (lf 90170288734244) (lf 1958119) (lf 1958119)) (lf 1089582))) (node (node (node (lf 1384593) (lf 9150548925446248644652) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 124804502323220) (lf 12550840499) (lf 12550840499)) (node (lf 12765696389844703002698) (lf 747675607227482126) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16712122612) (lf 7305658340891777351716) (lf 16712122612) (lf 16712122612))) (node (node (lf 12013756563) (lf 1116991671688085556) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 124805710315558) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018337) (lf 8117288049742616723476) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 104459510726712) (lf 3375413) (lf 3375413))) (node (node (lf 6375858209) (lf 9150611983537613340730) (lf 6375858209) (lf 6375858209)) (node (lf 7047028805) (lf 6051198665889813790732) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 8117288050842128351254) (lf 15638257865) (lf 15638257865)) (lf 3391845)) (node (node (lf 11879653541) (lf 8486511197877514797142) (lf 11879653541) (lf 11879653541)) (node (lf 14027432137) (lf 855760900920426508) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 1044931880908816432) (lf 974965) (lf 974965)) (lf 12483338298))) (node (node (node (lf 7453250302387237781643) (lf 1008906378532012078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 1022424877619511318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321755) (lf 999877188910546958) (lf 6510321755) (lf 6510321755)) (node (lf 140203773386943) (lf 990882084149493796) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838921751) (lf 9372062981116543303732) (lf 5838921751) (lf 5838921751)) (node (lf 140200551866551) (lf 127558583386168) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709890896033) (lf 792714902036152340) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 104459510726716) (lf 3506491) (lf 3506491))) (node (node (lf 123156108083344) (lf 136353133035596) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698520779) (lf 8117243009348296425484) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 936831191234314262) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3482023)) (node (node (lf 33538393350181) (lf 139652607492186) (lf 33538393350181) (lf 33538393350181)) (node (lf 981902380672499858) (lf 5903624714399380570126) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 891817190159335486) (lf 2056403) (lf 2056403)) (lf 1026938371845161046))))))
set_option maxRecDepth 524288 in
private def p26919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39941158c5a9c3f19ac0f582e505811b26004855d105200ac014804b000e00b402c87bf0376417482f80090aba20a40158029005a387c017852b103e00242a7830f0c2a142411d82470f6e16840f3851d0ec21e44364820b05b60c2417c87dea0bf1f2430d8e5f1c3f1f640d78ce5175604ec70f505d805600b482e82850f914176017852b103e00a401681910f6e416e1238224a06316442ec4fdd8da21bf27c4cf890bd5397e015802d04ba0a2a11bc5b70c6606bc7ee823697730714575480785f20aaa34ac5c10d05002600485ed0cc50f0e17c82ac813f16fc2a34009801220ec31b865c80131fb400484bd100e18ec32d40098012091c8184009805e14ac40f87b7001220a431c865c80131684001804b00aa027c3df800700b214d40dd8009206e1f62004c05b0012012c29a834b0c56079c2dc8667005200b417981af07863f440ff820117710f0e31585b90cce0bcc0d78c571cbe0f0c34a50378c7a1972295c50f0a5540c6014802d044914ae30c85630a551d8e3bf876293af16cc29c46a38f1a1a8c024498f87b240c402447cd809240dc0c947958f2e1e0c2f546ad877e1f32250c7950d5912764c7849d093e12844cc498f931e26a425889e2931f12cc25b898e9337266c25e89d688fb416c23e89790902271223ec47b08fa25c282dc9f320b325dc24389bea0af1bbc36c5055813226ca829c3e900d1414617288b8a09f23cc25b88e0a09b18ac3198940a097094c12a88c4a0931e7c373c7910dcd411e30a87858f221e142f55045a05e27fc4d984b113e13f9e31585b3086e10d424d833b0cf23f9c29c50438eda1bf27e9c631083e3f4c29c46ab8f2a1aaa817d043096640ba821c9db097a2682820c5630cb940fe0658068a07b1744187503b8bee17bc32f50398e5a103281bc6c10d4140d67b786e4a067114c352c0490d4a1d12818d0310d451d0e1ed874320631e3439341398cde19c409bc139002604da817c4b7132d40b6126824b00d11ce6162842308bd1c7e80d84750b3a0ff41fd81f303de007a35dc26d04d63faa35cc66904aa0b2422c84238e021c143a9416d8d760f3427784f5084605b439c87910d711aee38f87210f221dfc39c86bb084613cc0b6502b8cda18fc2e18682a03318d480c50298f221ce2802d0050d05409e3ad8722a04b1c1438050238dd21db63bf876c9f9b19ac1748fcca04319ac251845aa03f3f942ce471b8f361c6a80ec0bf0139406e2c9860308e9406607f829ea02f0cfc29c5015827e330a809c083064a0e5a808c67104ca0be416c500f86de01a27b0c6711eba0b5c7b0826b04da3fc2806c6a500913d76338859b03ea07dc7ae46ef8f1a1bba3b9c7730f2e1c72805c7470de71d54379500987e61082803c5a70ba540162fe82d08eef1ddc2bf50038b821a027f6c6710c0e09ac1368fed08ed400633884710c0e0b627c0c67102620e147c08fff8ce207dc09882d69ffb0184032817e8eb3170434346998d321d6221cc0d9021d10ce21c85fb086514f6285853c9ff719043404ff997c6051c7814ff783ba07642964ff58a2214540dd477182f60c2234ec69d0ee215fa3a8c6990ea13fce3cb874a9fe30e147f64fef80fa04bc7f6c383003d3fae1c0837d003d3e0e7c1874a9fd3006c09a4fe78ed61e7a7f2c5130a2a007a38bc77f0e2d3f8e2d78f9e9fc30fc424084569fbf16ac2ce46d58a1e16b47cf46958a1615fc3b986950d9a1da43ce82390a7a0f1433c469b8d361b527eec53b1fb71b3c3b5c7910ed53f660f582309faf16442c0821c9fab16442c682d09ecf3d9c2bf4fd38eda1dfc39d4fd18cf23f0c1184fcf848e08727e6c25505813f2e0f5825505913f261f7841e872b0e543a4c7490f361c4a7e3c6670cf23f0c11b46d18efe1b427e2c66703d60bb411c86791f871b443bf87a0837300fc0dc4fc18576012437886a58efa1a927dfc3150695150601f854103750a3e01681d90306069a142c2850bea0a3a7dec03f03b606e27ddc3f508e1035606b80d50c113ee612f82d09f6f041c32481089f6b09741564fb38056186c07b4fb18bfa181c2184faf89fa17627d6c3031d72052c7654fab830606940d1861d05113ea60c181a49f4701047d14fa7807e07bc0dd4fa583b6076410e4fa386360d227d0c2cd031207e27accf59069e0d9c1b483b09f3f19c40f8859c81df034c0774f9d83a60ae27cdc133026a0b34236859c88570dfc2ce44278856109c3044f9980820dac0344f978a2219b431f86089f2b022c04685af0439022e014808a8d831e543604f93807e076c0df470d8f261c321eec3dd00d13e46164816f0df31be43cb86b69f1f0bac04c816a8d2f064417086969f1b199c31782f50cf13e2e1b880689f131e143c886fa9f0f034407a4f858cce0bbc7ba8f710cf11a5e24683250c26020c28485210ec21a5c36487151eda15f41cb46f78f361bda7c1c6950f393e0630384769eb73d6c23b4f7f8ce207c416a4f6d8b463db27b4c5090c2a16847b44f7d84be0a327bdc50f0a553de632486089eef19bc1bf84749eeb199c17782df03d20b127b9c0ff02d13dc63ce8f6f8f2e1be27b6c083041d3dae12982c09ed306442904f678f2e1dca7b2c31506ce186419a47998f361e627b1c6990f453d8623a860705ad3d7e04181509ebb11d47adc3fb07fa007a7acc31b06a1) (q (ReplayFast.packedGroup 6 0x146c20587330ec9425e06080a0a1171b243a74f578ca63d5a841c48f08dd41de0e98fc0a0e3077c0d5506d87e209161bc8456848709141218068a0d7102c830c72f0e99416e06c8106a02f1a9c36e824087f310cc21883f9020d401626283f508dd3f9e192851a9fc303240bf4fd383d60b221bdc0bf014102560f3877680030dec04a80009fa30c541a6400180021a7a3b3c3770ecd05b6256816c9f97199c7f3409b8072026a38fc66f0e3d1ce633587389f8f199c7e84f918cd63e4203cc03b00f1087e287821e9f8b142c7e946b985ce1ae27d5c5bb1f8d3d6e3378f5a9f4b00b47d54f9580523e527b5c2f1210508de28582369ec718c480b4f598cda40124ebc5bb1f89201e0208f588d27199c34947af8736422a3d6c50b1ec51e6e33390768f2f18ec8384103820641b23c9c5fb20c11c8633687208f2304fc835404b827a012a3c7c66b1ed51e3628589d68f1716a482d478984ca201a3bfc63b086d1df60f88fa48ef30b947e547678cd23f82162c66b0589146e284851a8a73142c29c4195804a06520cbc025032d064e01281928653009c1944327804e0c9a195c027065502160108084820300d408040eb804603aa0d8c03703610d0e01c8342868300e41a0453b8a1614ea3afc7970ebd1d6e3cd87788e6b1e6c3b347298f361cd2383c77d0e0d1b6e3be86da8e231df4394470f8efa1c42358c78d0d611abe3c686ae8e0b1e3438746eb8e0a1baa35fc7050d7d1ad638286b48e7b1d6c39e47338eb61cca38cc75b0e311af63ad86bc8d671d6c35947778efe1dda3b0c7910f1d1b863c886e08e5f1e44397470b8f221d82381c7030e151cae381872a8eab1c0c3d746dd8eaa1b72363c7550d8d1b0e3aa86c28f0f1d543d640018f260002362c7930d8917ae3c585ea8f031e242f5477b8f0e17aa3bcc7810bd515fe3bd857e8eeb1de42bf46a98eea15fa024c6a900911a9e35380488d431a84024469f8d3e0122380c7010e0a1e9433c457789760bbc16185e90cce0b142be85e30aee19e43ce874b8f2e1d2c22f42c18cd60b02164c66b05910b0e33582c2858f19ac16346798cce19e222dc66908b5117e334845e88af19a422b44598cd2116222ec66908b91476284851c8a3f142428f45218a12148234bc5a30d2d42260209088a0bf19b482f46958cda1a5280ec03b2039027e288809ea0bb169c82e47598cda1d62801c66d20053fee3368ffa9f6f00f47db509583b206e27fbc50f1fed3efe0208fbe887300f421c4fbb8cde3eea7dcc6711f713ea60ec8fa89f4301ec7d040ef805603ba0ddc03f037506f601f81bc838300fc0e0434d80820d321a8c04106a10d2e020834a869301041a4434f80820d3a342c66d0d091a0e33686828d0f19b434346818cda1a020dfc03f037d069601681a488e719bc23944718cde11c216cc67105b111de337847688df19bc23744758cde11d2047c029011d0236014808c831b14540c6431d8a260c7207ac02b01e903c601580f0814700ec051454d8a2215327c3c02b1f0d042601e8108821700f4085410f807a043a086c03d0219028601d80a0813b00ec04e409180520242079c02b01e5041e01e810681ef00ac07b452d8a1e14b2298c50f0a61152e288854a8a9314442a445478a22151a2a2c5110a89068e01681a2835700b40d541a7805a069a0d4c02d03510cce0178332866300bc1984337805e0cda19ac02f06690ce6017833885a319c416842d38ce20b4a16ac67105a90b5e33882d68a5f143c29745338a1e14ca843c03b210d3cc60168f308a571694295501b8cde406a7fac03f1fe93d960178f648ee71dcc2bf5093812a3f02349c2f7098241da000c6930001026e05c809aa12302e47e0409b86ae263a03cc09b00ee01e42ce508f88ca04da03fc60901c601fa846c59503ee07d430483f707f2007a71dd08d1c7213bc71d508d89ea13cc789407f8b2a164c03f8fe49d0f3a1c75882971ae9422e27c83ea9ec716cc29d47238cce16e41e586791ec61c8a843c0c1210d422618d834aa10f01e404e50858cd219ac4ac50838b76130c04c8f8d1f8608e2840c4c30982265a83fc4af20fb12ec4f9507b8cd2199c4ff5079808210ca83bc5b70c5619e210fc5150b2a069c10f50758a12142c505507386ea0f4c1e544aba0e612ac2538996a0e7269c25e89e0a0e30414157506f8c76418421a46658b7616cc45946638cc617b4332506d87f210da833d06712e2120c4bb506b82762e42798c051001e069a69ccd39182a0efc69a4f2d99123cc41df8f2ca0d3002c0068134a0cf123424289bea0cb142c2db8633035e14ea831c11d1f8141862f9865e9cb706440d78e5a9cbb144472e505f8c6e1a526b2ce6f1aca0a5c72d46cb8efe1b2a82ec029005e0f841dd4f6b83d63daa72ec55d0c72027a672c23b04612b2e2ae87838b7e1752390c2ff0d2910062008f048d931dfc39044018a323be202acdb1009704ec5c440098d9200242ae88290a9e00bc295881f0a1200ac0258007005a01643df81bb0b6e417402a87d90c6606bc5658e5d19ca14ec3b487970f060a142ae88290fb218cc017852b103e14243e4861504a217ac20087f880ab01543e4861b1cbd015631e8059009600242ae80070376417402a82ab0bea197a02ac7bf00aa00a4001804b005a0c0c17c87df044a026c3db82db1cb6) (ReplayFast.packedGroup 6 0x53c910c6b30dfd487e06980f4a43b03bc02792028dbf1bdc36f521b8026023290cc519157526de05a9016936b143c28889b70aa226d2908c5f90c061444289834b086d2bfe57f86510ca62bea57fcaff0caa2cda907d20f2421485e2be845ca42b143c28a81e1034d42662cf83252131092612485d8a427143c2898334a4232afc2778ac0a41f13cc27a8b2a94ef0a5c53b52038056480a906cad914e609d457f520b8f3a3dbc1615209a41228dc09d8a6ea41304fc0a18a1ca40f2b3428c8af69337031c1f5449d8ce612744cd4a8d964e2cd420d8a8ca40b076c0dd409b877e026a557caaf167604fc0a18a731476480e069806f1fc943be30e90ee8d4b1a94226470f8e1e1d12900c5ad1ef547fe18a83348657113419587078e0e1d128fec183034547ee062808aa3f3099432382ac8a9717f42fa8f7b062a152a8fbc26b03ea0b428fac54d215a15128f9c5af044547c609890e8a3a718dc8e951ef97b63a041008ebca1b3032c86c51ed8b4e0f9406183b6a3d702f484e51e98b9e17242ce51e7898612bc44a51e586fe123c2394fed8c0e3fb28f1c59b03ea07dc7ad51e18a0a05ec0be91e10ad6198a8f0c0690ada198a8efc5bf0aba174a88ec5db031e44728eec5c123a5476e31e82ac8bbb0bec81545db8bba16042ed51d98b4e0f842e94f638a163d8a8ebc12902114756303846108d63d7416c51d385f61a0a8e8c2fb22093fb623b83851fd9473e1fa8430a39b06648d151cb88d63d828e4c06f05a9471e18f851aa38b13147dd51c3898a420a8e0c6ab0dad46fe3228544a37b15642df85d2a37717047fd51b98ca2102a8dbc7630e9d46d638c8764a367131c34051b183c206aa8d7c36f06710cce1b78332a35b158c33151ab867e3f128d4c25d0c113dce17a8f72a34f17f414351a5898a10c28d1c25f050d468635e8168a21f06842d6821ca1df16b4877476f8ce2443a375d065035e1dbc375829ea33f15b40048068a33b03548c8519b81ba036c3045199817a02728cbc407019e03aa1ddc5810b1e0ed21d9c3bb0b0e0eca8cac3af074216728c9c26b03ea0b5a8c8c12b01e1463e01080b30d3d46362c4859b076d462e2e585c50b3946262d2856ea30f0dac2a1834aa30b12b42548890a3070dac1a7485f8b02163c1db485990be1124221885890bf216c21e885ea303190c34242b1873a0ea42ce42a9856217f4154517f874a031c00b808c830f061c0d3517d8a4e069a8bdc0d301e138de66b81471c6d45e62948334a2ef01bc046517580f604d27e8c3151fa2156c19a517380da02ec04e51718c0a17e4157516f80e2031c046516d83be069a807c02f201d45ae2948338a2d30fd421a516787e60fbc4df4ced8046009c0128ceca2cb2c8c5738537166d458e2fe860708693f461b38fd08ec31d843cf5161842a06928afc2eb03d63e3c37c82c4a2b718ec8ad515d835e3daa8adc67104be186c16b85950c113de633882651ef145663cf9148a2af0efc212515584da0b5a8a9c0c301214546094810ca29f02f4050514d80de04d28a5c0750269452617b91478b7619e28a2c0e904f5450e17d913aa283099417c82d2a27f132c249513d87de43e289dc2d305aa17f42c88682a273099417f82d2a26f167c888513586ee0e5a899c0e908210ffe07083ff002e04d2846d08d05a144c631e90f6a25f0364084512d83ce438a895c05d01e144a616e85769f8f16ec7e3512784ca0be416851258322185428e512384a21e12890c25d213d447e17c8308a23b153c28e511b8c4a1e1288cc2670375445e1758fd2a22b0974143511387e21162888c3250a41443e12f908d1f7144361bc85bd079d442e0d790188aff02641ba82390d3615fa884c6d90dde0af2850c61d21413f5684682d68d0f1a1434385fd1fa9441e30e8f7aa20b18dc342510380da007a87ac2fb21ea1a1a880c099046d43fe31d90f6a1fb16e47c650fb8c6e43da87cc0ff0843110421050f78c36197a87ac5911f7143ce0938106a1e3097c16b50ef834214b2811d023053543b628586330f0943ae12f82d2812b16f404a50e983ee0b52873c23b21c5439607f8d90a1c702642de8234a1c302642de90728e7b1cf421050df8b36088286ec0ff0c6a402286dc379013216f41e550d981860ed286bc5ab034943561f981eb0d71434e02f806302fd43462f685f51faa1a0a80fc131025e0b3480f50cf84be0a22866cda902aa3272865c129020d43260d085ad0a65431e0f482c4a18b07c416850c384be1822860c1f11f7142fe038808aa17b066410e508386fe420a85dc48508b542e63598150a16f18fc2e186808e0b1c14393472d8ec6146a394c3250b3e184c1f7840b0e621cb43b187290a36107c2a790b3867615122a5c5450a9616047fb90b2a16b061c0d150b38372060c29650b1862a0d22857c59f087a184c1f78487064a102c1c987170e611cf639e8780a15b07740dc506b81b23eda381c3270e060122197c5ab065e3dea795c32520d51d2e1bc83f30e961da26cecd9d02c23caa855d0290e991b7636e86a68e030bbc3808576a15301d405150a781aa03ca852c6a70dba08fa851c5511fcf167c7f34ef78caa194477b4f579eae3bca835c48120d61d9a850c1a1050d38666f386531c31427e30d8288a03b01d480e509d80ea027284dc54f0cc53d7e0bb8f5ea133))) (q (q (ReplayFast.packedGroup 6 0x26461a52cf830606ea966c25d21414b2e2b18619206d113e323854c8897077c0d140458896011422752c9818e0242963c369069d0cae1b7832a8e1f105c26d83410e1e11321a0c417077a0d02883c1a3220e06920cac18103294b1630c852ca587030484e516b86de45aa960c529034d4afe2d485d6a57b031494d52bb819605fa95cc0c7074e45da95bc011066945e60d2801d22f14abe0ae8c20a55318ec21d4f8b83c63e2a952c07d00f61672933c0c724cd3fde7fb81baa547098400f4b7596ea0524657503f9eb640d6097801e8e0f04a481f429f84aa0a7c81a82c0864f1c1c19352a18c821a52861c671218502fe05f80789fa30dd41c94d358c761e4c2184c938a26144430185f908622fee1b4834a900f201c5fd89c4990b11cc23a83f509a52fee403928f08f24a944f98bfb08de0fd44f08c85097e269a642c807254a11e494789f301ae2fec23785f30c0e32141fa92a313c23ff469e8cb70806110420d8d31140a34d47e89290990b03a414488f697f711e440392a5251e27cc06b848d12f22fec6498a05140e183c24d848d12f211e44d384d30b720fd423a91ed213a4a840a484090296101407488f72552321445652a98c460b8c33c8bd71daa0a143d0865300de022c0c781a10ec6147c50052a1a3da42744d385b9140a188c0b892a105c619e43d186bd02d6026445652a1915a4a5617b80991815324e5028ffd2542278422089a725424a8c4f0866f23da169c2e092950bf617e433e863f08ea1674501834f19254a564d389e10d2a0bf405088ad255224ba5fdc479100e4a9494789f301ae12344bc9295254243ec31b89e1254622b447b89a7013203a48f6869501420bf45fd80ff125d4a56403928f13e612344bc92a508f24abc94a84d2a56b452445652b39ee61afc3d28f8c875319bc1d4806f2036495294ac1291ffa0fd43bf929506964ac62ae8662a52b01747fe80170a264a6418a92952486022c33185c51fc54a5694a83b0a55f47b40bf52ad85f64342955c26505f24312951c129254604241fe846ea55303fc04c8c26a54f066c0c652a5a51e12344f9837f12f1201e2448806878709941e1510ba21605aa951c12901bb03748978474a5430fd4265846ea2171af43d140d7825603c48bd80d708e9201e947847902e226fc245897106fe201c17183032216275425785a7131616e495086790c4618ac4e88acb13994a864c582e30f461af40b5929f81322282885c2e305fa0bec48f8953114219ac12a87790df61bfc37386bd253e11bc85b83f5139a442c4dd529f89363e3c4c55299802e006c1fd813308e9201e27388069b3b0b741614807900e275423c928f137e122c4b8837f253211d44c5928f137e0dfc23c91ed253e01d46ce529f931602746cec8a1190b026417b8c84900f11e494789bf091625c41bf929908de11d433784cb1376262c273869523da17042d385f90c7e190c2ce89cd100e10e4649c07b067e02746ce8c92a53b030c94dc06f01154a6694789bf0bf64a6434a89d4a5330fec1fe848b12e20dfc3fd87f908f24a648ea8473026247dc00f529987ea26ec254866f0c0617ec2f9919d12a60bbc94c84e71c054a661fe813300de11ac94bcbe3029234aa947c47f251d3d2e64e8f53077e3d2a94ac5af01160eca949c5bf0a894a462fd85f30cb53f1619f85511f894a3e24189c48e8b40343a28450a51b1694296528b8cae09d44765289814e2eea943c2130b394a16158808ca50713f40bf528185f61342915c0c7245549fe13a82bc844b004c04e421b84361624112527d88ca124a195c5290add011e009808a8087011c021832a8e0f1c1c226527b86d60d2a93cc36f066949de1b5834ca4eb068c90081a6a4e70dac1a4527181860232937c0c3011549b618a8367066149ae1d283eaa4d30d5c1a042bb83920aea150c2a1054e182205dc06d01760232933c3a5011949960688108a4c707847cc526180de3e52001c003001601a292bd25701e1497e06a80f0a4bb032c1f5525b89fa266a92cc0f324af3ecc06a470380720c4c381525580e201cc2ce500b88a6402c15e517986de45e28fec1d923f909262d48248a4a702ec04552518052030c034524f86320cda926c2010109492e02e80650b4e0faa924c4fb02fd491e293828ea48b1a9c37982b881bb10a406e8108832f07140c08196a4870fac920c5a7077142c61b390b09f1703347c5523f8376005404e523d804e0d74806404b80962d6a59eca9d02822882579c21d044603140464ad988362a3a3afc75f0ed1137e59b84df16792b362ca8ad894c300f401f917094bf29845668af304ee297a5dcc0a914912b6611192370441072e0e58bb915b148ee036809ca4671654302850f0a2a17c4110821d240648ca91cd00d0cae1bc415e52378a1e14548b65235817202ac52452338512069a918c12701a203c2917c297117929869178a6104e22962917c27304ea2b3a916cadf04e62972915c3a70119072e0e881cb15912cae013802515a11f360c087cc94ab2a7409e8a54958b02bc05b8a32945b26d44dc44f189e228b409d8a6089e304f42784a678016013404644f182822872271c4e315822b1426d8abe89c7138c59584df165d138e27884e31669294e533841b14a548a637e82c694e3101c5384a6394c6101c5875227825603da912c2c32447) (ReplayFast.packedGroup 6 0x16ec20a89a726d23f0c04c910b22923e144eb817302ea1e743d181c704823dbc35e86d9059205bc358825b02014ad6456823b1f87281c4d3936921c63f0c8a44d2da6da281c95a92d512b64be445688f701d20bdc69689e10882349c90f8e029a5b22b417b92f91032205c1fa8d2d061a489c68686551a4d34b6125864925f2099432682ad055648c40828ff51a1a40b47bc86530c3e159469652d5a6da281c3118a0705de4b5447b80e905ba0c249138d16a5ab281c177825d060e08ec12388ad10ca16ec0f58f751f0a1bf426086d113c208c432492d4a56b4db4503862320ff41fc9bf87510f464ad29c4c5590ba94e1e2de83750d394e163a7933d86f24cf29c1c643099a1a129c0c24706154dfe4f9907f26b2444a9bec59104413dee2d28f7aa5f3430413293731f7217b432391f705a64be42c482891fee48c4154537b865a0c72976d2eb25da11ba9bcc5510f594dde2d48220a6eb47dc0dd5373a55609947da82ab24623e929b8c09918294dbe12981eb058d4db632182fd0d29493e18b924f08ed4d762cf935ca6c3163c9b0536b899646ea9b4ca070986269a2bdc2551eae0fbc2bd8736a6cf0fbc9b2d0ed0df54d8e0308330a6c30fd42658476a6bf12344bc428d805a00ac146535d864a183c385872f22223f9c0c78657050a0394209453d835e14f2836c4b720d915ee3358f6f0af54d6e323809e9f0707640dd42459f06091283ed07d13ea12e44d4408580d6029c0425359a51e27ca9abc01724f14d5632084cb0d094d4e47b9123125d1b7e36f8d9c9ff7132c7fd457b8af61e52872c44121c9390e6438d9302aa390a9a8c36d06714d3e0a38b82a69311ec9a4534d8b8615129a5c0bd00f14d2624f906c9e570fc4795532787de4c9a210c3ef08414d1e1f085a7091e4d161bf83b6a237142c88d4ff184c23fc22bdc57b0bce0b028abc0ff0c6a455c0b74b13864a3f42531ca6316254d0e1ae8744a68318e42a2533f8bfa198299ec5bd0eed4cee01f80410a994ce604c8c72a6470fc4991533783060aba99ac5ab1ef54cce01180270821486e02e921aa663035407a46e38e661b8a997c4071ca5146e2d0851aa57f16fc95f4481a36a12023c0c40b0e661e027d2cfa505094cb61fa8608a26b13148e74481890244d2995c01301e12f365e6838b1791117637d845d265315e43c2532788821032992cfdd21c538d6335874d0ea61e148128d0f8af60b222a5ce351a1e152a991c37908b94c86016802904354c7e26391e4a63b005c00d81328843189c2104bd19dda0e345e8442b8b4e10aa891c629224538f6322809e841b020c2d1820c97b3347c5ec813b1c794c6e22089f0a633438c9888ff30d994c5e2d18776a62b35740b18c509ab3312c6ac81631c7d4b660a381491c7938d62a5840508123b9a6c1cd57255e36326abc15902aa31fa624cd831891343e68784031a25312671a8d5702c631226c1d2d91b06057460f4b7396e6051c6548ce102c62ffa5b9cba71686058c5b9531383e243c2988c3f109720de422f4c1d82ba30727f6d1e31fda0b5a1d6c4091a4d0e7e1cf83ad0b392dbe09e814116dd4c3e92a808ca61b04f40a08b60a617470c09a4af395e601bc1115309818a02427f4c5810e57163c1d84317862e0cda298c0171fd114b600d80f487af012439583d6862b14b42988367062a16ac198530780820d1c00f5305818e4a6a2a5cef11a2a101c774431b8c0e17f42a58529260a14fc18d86d4a60b47d42c7831ca6070a249188fb4a00340042cd847293df27f44d884b113dd4c0613592e105b14bfe0dd82a88e9716d419f874b0a794bf633483f10f293b2e3b6853c9d873b2c68384071d854bee037808ea5f3097c97c80d305114be612f91a3034a018c0788288a5ef091c97ac5a90bb14bce36886e8a34f17b48d350bd83de42f203bd0a9014601dc16b496f86fe169c80f485b92de020c42d52f18476176a977c37f08e53fc630382631fe211da976c385003d4bae1fd838308dd0f8e1bf8fe287bb0f8c1ee52e99ede0b22973c5a925cb07c410e52e3a5c2464a306c60d13a1408e0d7902323e71544832510b8b76130c04c910b0cf1470e1fa91c2a2db16bc8f9916d04414b8600a801902694ace04182e11759472604780712391414e1f390529b3b094c6ce457f8b7a15fa805c1252015467e2b5919e9fab19c47ea508d8ce2423280fc671203d3f2e2858fca864f0d74193470386aa1c0a919c58324651d2e25c874aa1f318d487c4f5f89163d7a8e5c4c125653dce2608f728dd718cc375513d88c2472a7abc63522791c0625d87009e57184c7954ef79dee3d5a10fc583043d3e960ec8fa4a5bb095496e52db8b864b6a1a0c35906811c1e01e870687530e9c1d4524d816249322a0c1dd0a814a661c19298a4b70e7492d51978232465a870c4ad21c10cae0f0832aa5830784960517d83c245f2932c12724c92b362c18acc9ec716d47b151bd8b4a46f28b0c1df22c143f626190fc8f5b18ac3d641038c76040a3c6c62b0f191e2631e87888ef319ac3bc47218c861c82929c06d24a54b7e095917aa3ff0d9c8ff50c98c3a432284ac18321293efe1b38fbe9f5300b47d452dd83d20ba416052db8c7e47d296cc15502b231da951c26325454b5e09d8d0aa5ab06b415550db8972436a969c63720053d6617d8f58a5a3)) (q (ReplayFast.packedGroup 6 0x47ea87cc4a921f14f0604c84ad18a9499e36f8878a21f1b7c47d50c9848e43240d0910f1fae1e2c0f9926725ed4efe1928fd0a44315642974f5fa77648847af53bd80ba0faa7e8c3d31fa14eee12a82e705853f6e0d78fdb23e54ee61ba8772a76f170c2a3934d035a0cec11c83cd276b409c369428185ce0a0270fc2551c3d4ece26491ba858307ac1604d0f9a1e1e529d8c44313754c5e2dc9316a38f175c1d8854f238d4ebe09e8cb4a75b27348f988a088bb19ac307845c848b4ea425b8244a75703fc4ed535f857e4d7a8b7c5a9048e086c7eb821d22de4bda3bdc33b0f191cb63bd86510e594ea62dc84b70cf14e9e2dc84bd0cf11b7e36f912d8c1e095489653a5a5ee17542b09052a6a716ec9a953a38b0e163c2ea50b9a1721bfa9d0c2dd10f14e162478502a6bf4d7c9c2823b05d20954123884503d60b2437e93898da2438c42b538585d219cc148830105be4da676693618caa3bfa9afc67305224c9a9aad10b10ad4d4e2dc8898a64f0c0418352b59f7a0c3a8dfc3e10bb515262df8548a277091c18750ef8eda419283fc55f0c8a16fc1a285449f130c0418447818a120c943c04f6b8c8a10d2085c12702150406080831b125d2a9e04c910c950704f43724819a6c23fea22cc48307e218a422084588af317ec340431b86362a9c18d860f05c618a440c8a831ed6256c2bc89f29ed725744fa866b04aa11761f884831c6a1172541c31b15062a9e17d8f6a950718a418d82e30202183c7b5895b0cd62a9c54188ac954f095426590b7115a1de437e86fb0eda1b9c9c98a02950727841f7844101fe43945418aa69ed7281c40cc6730cce0c6c17181010c1e20644bc88ad0b763e244d3936921fa02641ba87a10f3e1d8c364876d0dce0f3c19d8f6b140241fc501850b272643bc832507f8b7e19142ac85449ed7183c8f98fe71406153c2df91be903318a440c845520fd206633986670c520c6c17181010c1e44ec338881913e622b45008f891ed64da450191490a161e843cf876d0dce4e4c83289a721df17a42a7915d26a643bc4324f6b8a1e16fc32285590856269c04f81e5035a3daa40cc31b227619cc3148101103227cc4568f8926d245243d0876d23e6280c45685bb102e19c42d3867305c614442df864512de10ac4d393692326079487e809923ea4ad43d0833b0bb2456636483d107993e2631489e11f1213048149158a27719cc18d8101060144b615b827b81d20b7413d50e584aa18a430783ef0f0a1bec3bc50ab833e15ba3afd1f30ebe428a7e1c60f1f8515e612a83f10cd218a430788ad222e15e437d849b223642dc501428184aa19a4140845d88ba42aa868c23b225941b62d485d4a09316fc9c45023896a15e27c4d39113c12a0e12a84390ef22a0c7c4476f83de4b0218dc101063624ba372c60f264d0c6e372831b0202183c81586872276434424d902326b222b44f98a030cd20fc4889850b0e9a1dbc9a950238dca0c6c89d9355204622b23b7c6e504be0a3418d8819204619043b7502385e2439258ac2f1115d0c6e503831b08aa1b9445682f3251e124c58a902311ee0adc7705023a182097c7dc82d303ca408c30e828925be0c22811c865251e19a450089a70b424e14836431b93e6281c08086e520464e8447b80e9115a0bcc47b8251102e20642d291f723e24d7c00f80f51a2e0b8443290c5048e4b9c18d936920914d7e136812f05a5408e4f993a1140e18a43728a0111ee0adc12888ad05e6408c50185110b7e4e8c9af84991dc14e8e47b8a010ce20f8c215886503ea06440d48e70a743281c3728fb903ca18a445682f3256a0c1a872c101087243944f050498c5223dc456866514060adc17981af0cf2412414d539f848e4b9a96ec2df25b94e762f68694a73706bc37d86e705354e661239110a72f0da41f55395803204ca481c2f512054e462608f568dcb1b944ad939502024e429cac6e505ce256a9c8c2eb10fd3b2e17288ae9623466c08749df9d961cea3b4c3f508ee4e447dd46e582022c444ad9395125e4d5481589df0cd6183c314825513c2280c1f787950dca1da49cb539582024e544975397915a4e4e3149392a72b256c12a8629272a281c90589a6a72b0b7c4328247060d4e4e0d790650ca60a6a821c779208641929c8c37f093145760f3915ca71316949c4538f86e20faa90bc1eb270d2c46842921712b64d642498b150202183c49789f30c520fc43c28e350df642aa4efc50b162211044ef5217820224bc12a895aa157485c1645009a43e03d413682d288b303fc25a90092156116298bc375262d428e30790a29fb73f6c11c538d83ba06fa2bcc2e704aa19ac1f8828108be15f42bc8f8905910a0617382551c69082632a827b0502179c0fe82090eed4e2e095817ea6ff191c7c1c1831f054ca60379270a5f30be497c52f188823472905c5b905de130c90586788733020c19285a10ec61c5c3658fe70732083496ac54f07a24bc2674c19105c233a28dcc6270eb541861fa8f78a0734a94099475b8c1e0fbc220875b2071115e206906108ad44462cf91111fce063c2a78fd70ba93f0e19291b91fcd34b612e82aa8d6319ac88b8e350df64ca422f425b8d9217641e890da82030a449b68a070c4634b417182f912b622b42dd810113c213047c28865048e0c3c0b8910b134d040645681eb140e) (ReplayFast.packedGroup 6 0x19ac12a80ff0c6a1cf27c8c0ff1f2143260f588b4a15f0dfc23b5075859a407c57981991fdd3d5e2e6859c9c6b1d3c364910c93cf3d8427d8fec93af0f4497b497b85f24dca4b7d231050924de2e091b29043123c7bb40fd8c3a186c2f689cb141a03f4508820d0d29179e4b78498841b0bec17e907481fb187430d8a0d139603f4344810081fb18744d588b10c3a186c50680fd1422188c2f3896105de16e426186790f461af44e5820d126e17d42f687398132275c0b781ad01f20aba2f3c61d0c36283407e8a110c46272c2fa85f30bce1ce44fb908325f224dc45882f51042219c4d5910b02e244ea410c823103e3fb44bd81fb01064bec45889ab00ee02642618b568e73188c24184bb22261d443d191491161179e24d861d0c36283407e8a110c46272c97c8937116245243cf879d20523fcc7ab89e7098a27dc98889aa81fb187430d8a0d139603f44b090f50992131c4f389f708b24be449b40fd8c3a272c30d8a0d032e24dc45885ed1356182c07e820585fa1a1207ec1eb05d616f404c881d1042126c26484c713ce27dc1f786270cd20de498893190e721d3c3a687531c6a1b4436490290d7e179c11c90db079e10847c7933d038e0d5c07e8205136d41d649b819712c1410630c904083fb07f41cb505187a60dd485750418c6e41027f3c24726ed3f4617e93829edb18f432f4f5f8b4e2512687c1db16b306240dc4b318d920f3a3e6c1c50f992a1e08681070c76466a077c12b01dd1e9e07f8d7c8f2b023c97d81f705ad1d6e009805d01e51c3e1ac870e8e5b0edc95e91c68af7169c2bd471582764b6237bc1f5260110ae337842a8dcb18b49d346e38c2644da306c6131fcd1176309860c86371684892429f8a9e15442a28a168503169c2ea419785020e643728197053e41242ac91bd049a4e5c3ad429f8732117415f8281032e126494c831b091211242e08ffb06a23d2414f82e5073211742e08ffb05021b940cb831b0912126422482bf25320d447a4829f166219ac872872c853f2294459833f1131065e3728517073211749af86290cd6135c263868d216e1d643d382e30d821bdc246871503d61e5437190e50a16443c07f90c90ef221a437e82df0d960a7c0cb8f6c8f2b1c541cc875905c642dc372845d0b823fec396c79513d6432454382df10c11c561cc875905c642dc22e86e50b823fec307872d24ce0b7c86488448def0e6485b828108ba17047fd87148dcb0e6422e85c11ff60a0415f86f7098e0c6c24c844909124a6459883371e861b941928b588def0e6422e85c11ff642dc83a86e5091a1bdc5acd3c713cd1cb612a866b114a22cc9b393ba8e2b19ac4be888d27a225d237bc62904aa19ac39683ef13d61d7c45246e5850219ac44690e512e91b7e2cf93be87330a049af820d063626041cc86e526be1bdc50890c90dbe240237bc2550c524d7c106831b050226041cc84890cd61cb41f789f113661c542d486e59ebe21ba1ccc4890c1e0b7416f890110de432437b8a110eca0c942cf87191fa226ca106c2810c1e4d7c12a84d71302123434687ab0db60b9c36f89010dca4eec37e86ff0ec61b2c35986f710de07a404183991eda08340a88a11039a08ec0ba9049047e2a1c50b46f78b52091c864911114211b969af86df12020a044c0860f05be21bc2d482472192284437b911087330b7c0f4848d0c1e0e6491446e381d244b437186e48def1d7437b877911712a1e3148e1f0e6e1bf432990ee8f2b1b7c477473784aa4e6c70f445d88ba4e1439b8281092e419c22e9385057e4ecc4ed8441026e385222ed35f13fe4d7c314825520a2117239bc62905020c6c2248a870c1e095433589db08fa12441f78b310f2a1cdc87c4a878b824a848dd8ffb13420b8c24d897708fa22a41e990e103d61c94364869b0eae438c27b885f84761e060b8830e8e2b2604243860f0b3e4efc38a870b1fce428c2a78a170c8a1e02396c60f0e591e062df85d50ba61514126834507d51cb62848781064a167c396475b8c7e4d3236fc2e70dbd0fb61f083b70766217c1be927923b10a0612a83ed06361d6c1408b5905ce05dc54388a50ef21bf437d86ff0eda1b9c35e939313d642dc24d8f8f132d2d669b589a111521be60bb84ad0ef21be47c7428187da0c6c307862907e211ec140475b87da1d6a543c3ef21f203fc254873f0d7e05a23adc31b26be05dc45c87790dfe1af44d984ad1f1d15ee1f085d887db2d649c293b30af60fb41f793cf13b515ee5ac93852766183c31482550cd615ec24d84c713b60b9c687457b8c1e2d649c293b304aa19ac15f8291216e4d949ea931f091e420c21c85fb07fa1a1409982e300de03fc3ad8a87058615ec37d84bf223626b29eac66b13f24f4445453658c1e095433588a513d64d943bc53858c1e18a41f8848305012d66307935f0c52095433582e708ba27fc8e189f107de2d6424d8d0e96b34d7c17382550c5211744ff91c313e203fc24782bf05224794841843907fa04cc037875b150e15ec25f89b2950f123c1bf814d02964e1406b8b588eb703fc1f7860f0c5209543358a8716fe17ac3ad9025028e4eea9e9c1eb264a387a2bdc2e70c1e18a42bd53d18a1643929e7c4c721054f3624689809a1f3d5c39b8f6f1a1d4f2e24189fea793170497b53c78cd6439445853c583be0c3a9e1d255048e)))) (q (q (ReplayFast.packedGroup 6 0x1b443b684110aee1fbc3f887eb0fda25ac44c82f51f1a47cc1f0879f0f3a26b481485bf058a4e442bd857325ee153c2af823b1342215c28d902d25fa16840f383230642044412b82590a3a3d9c7e38235038a0002208d35325f2108c887885d0202188c20890c1262607c42d4913b048e0b8c0b8817d044219e4885806f011a1e743d188831fe61af47b9931102d6439c4524411a6a64be4211910f10ba0404208888d11063e343cf879d20523fcc9c888a523864c4445444118eda1b249a992f90846443c42e81010cce03f428485ed05ee026420883cf067615c432cc5a1012915c6311884f10aa47cc43485bf0a9a15ec0d6823b1f551046211862322921e8c35e879f2052026417b86d10ec64be4887885d020215f42b8837306f2438c32c884f10c621549c884108cb317d403b92f90846443c42e81010cb2242c4bb939112ea1e542628b57040631fa32cc23b0bea01dc211910f10ba040433980fd0c1617cc2f685a707c215ec2ed85bf0a9e146c28e831f03fe05bc1d88c7f01f2123c26a8fcb13f115de97c89108ae717cc07e860b0be2169c1f0848f23860dfc41083e30e5a1684430455788820fbc7e24411a3862182162c5bf23b107b62d49074832717cc2f691a481cf0bbc211862301ce4d4c33c40e7884619941778659221e217408080fd04de182c3d0879f0f3a1e8c3b187170e5e3dbc35e82c50aee3dd416181e50ae615f40f685e90ec215542ab8781064a1234371841126660e5c1c9819301ce02cc09d86c10d4200cc0b5478181fa182c422878111191d8615f80fd0c16183428e818f0be622a4422888d0b5e088c4108089050a034c09946658cb2108c31185bb03d60bb433c879d1ede0b1232cc4230c46199488e82ef061e05c432c82df26a9196688e830f02e2108c887885d0202182c07e86230cca45243d087630f0a1e8c35e81eb0cb211041778c5d221605ac4b590e7132d199688e842310ba196422080fd221e040417786230be617b4187817102f61f0c45282df108a446c3b086650aa219e47e587a301f2468232cc659223b0b7c123823b08460bbc311884503d645249c487a08cb3108c887885d020203f417782bf0c4619cc2fa85ed0cb215ec9a985bf0cf21d843d087a30eda1af49bc830f264e06b40b882af01f205a232cc42310ba03f417786230c161964187817105be44749a986790f421e8c3b186bd0f0a05ac446809912d54476311884510aa4524246935d0f3d1966211910f10ba040407e82ef0c1617b432c87610b7e4cec187817b2236447416f8854a23b03f442e82ef05be0f2a88dc5bf0b524c849d243cb908a07ac1e58856a2230b7c42747618846188c18788b302e2442c4d646598c4615442d986590ec219e2873d1c3134242ce04c88a89f0b16fc859485da1ce108c3118953222221747c285bb1141444621190e712a60bbc3119110a1cf108c31190e721820b8c888d13b114205c4885898aa1cf03f442e85a1221e271421186230cce142445092f90b76452417b81e7123e1e843bb86d10eda4eb42df91110af6439c4c5511192e20dd44c5510f8d12108a864d1b5277d409e17582c4a0473aec63e822b1d3138f623b84fb08e92bce24b85008f372204174888683fb1c5c1ba81fd262d1e162d493988f030f84123911d10611ce60f887388eeb101c68b47398b522bcc9894553899a400a211c4230c36154c50c85c113a203f4284860b0bda4db48ee91b320063fec49e8965140a126c39e89ec8847186c45a8553143227444fd873912ca4db449e89af0ef2108c98847398c36154c9568a188aff18d481145538c3617b445a855305c60bcc176893d26e625922a9c61b116a26bc04c89d10aa615fc4fd84bb0b7617d42f693110e9e1d4c3a886d10d7e1e8c11c816f21fa06b407c82af127915fe07e861b0e72154c3ba89ed12fe167c45a86670a1215fc3ae9387135d15fe4bf859f116a16ec33389d10a1218342a789af06ea15fc2618777035a1e8471e879b14251dd630d80fd0e7225fc2cf88b50b76154c33385090c5a13048a487a10eee0dd44d747398c3626bc45a85530eea27b430d91c3140a1ce44b285ed0f0218bc4bd893c8f0305dc30d910b11691dd64d7862d0dca1e8436890e304761e0488547398c3622d433389d101fa142430585f50bda1dd44f6862d07de13048a4879f0f461e1435e8255127a1ce44d747758c36154c3ba88b513a231744fd91c3140a26bc257817722163e3c2f192e90d6d317625d848322261d4c3a890250f460b242f191488eeb186c45a855313a203f44bf89af0797167c2dd86670a1202641ba938709861dd47b3875d204e1b3430683cb25aa438a418c5a91fae1762200c4011cf1154e30d8c5d0c36154c45a4481864a120437145538c36154c4fd89d10906186c418893d0c5e07ac4b290c105c627442a989fb07e209144d748318c3607ac95589648aa7186c2f690c912ca25ec30d85531062091c43545538c36154c62ec86b1063079c45a45538c3643244b285f503ca0b5c16882e3127a18bc2b989d1106220b4417883301fa182c2f881fb0b524b9c11090bd135e063c8b98fef21fa3e7c3d088b5212a16fc3b1910b0132284c290851d02e606bc1918553136e3172864c61b219143d62f985ed0861277e4ef8424a1df10f44f650e58906444a39ec3ef087a) (q (ReplayFast.packedGroup 6 0x2640f689ff097203f421181fd13020f1c3a786c9221a0cec3b183e10b7a033430585f30bda47642af83cf0796147421b818f12dd07b600088b9019a108c0f6810101ce187430d8099046605dc19c837b014202f4187433998a2434c7fe856f193d08ce00080990b7a03f4066842303da040419c8981095a039c30e85f10bda16fc21582330a9a0cec8ff839707a20f343648757091205dc27b439786fe169c97b85d9076a01c48fd43398b3e183424390c88467000421181ed0b7a02642df8233035a040425685ed03ca16240c485d50ac206e44bd896905d608e436686d31ede1af419c817707a50ce64b4841110dd08ce0d68001019a03f42f885ed0476091c43781e704661b3c366870b1ede18344c0842b1a1e25ec208896883db000441d883d084603f430e85f30be217b40f685a70792123c8e19083104247fc1f6849b117216f41e585bf0a9a10ac8ec857b03ba0dbc10880c500d23e843b841ed8002033407e85091302167c306875d03da25a445c866b242d07b606680fd0002260430687650e321d7439a8375064a167c41d883d0846182c24690130672103c589839710de02042d49313218207c41108345215211940f685b10b8e22e450b80990a720ef4652441183ce0b7c81343d383e225a47c788b8879f168497b886e879726cc50b855713e10f262d383e107310f1e4ff93cb26450e661bf848f07610e4e10891fa868b41d486043238b360ec2066c423000227541c981010912033214fc96907322502066c423000227541c980e7020217b407e829f0676154450b85bf0a9e03344ff89b3093e4d241bc8f2b0e9e0c8c36485a70ba60f441e385bd1171033600089b3084600044ea8393020218742f680fd053e47fc19d854f0aa2285c04f85bf07920d1406685d30b4e260419283d30ca63b92066c42300022754073810101fa18742f883cb095a03321e5c9d50baa16a42d3886f1f5226044cd832517ce3b041008e84819b0f440d6823b019a0fac21581e5117216f404c83cd276a08ca1e4c5ed013e16fc00089d5084603f42f889f1094a0f2419185a70856174c2ea818907be343c1a492f9048e005c0fc43c98882189c39443938bda108c07e80010a9e154450b89d5079216fc1e5886f23b2187414f91ff11724f342a88a170b7e153c8ec89810b3e0e4c3b287190826404a1c9c551142e16fc2a791d913020c942cf84d70aaa1b8c1e787310e2e104c1c983970166081c58384110d1a0f6438887aa88270dd44d943cf879e26cc208c1e70b3e14241ba93870e26404a1e7c5e51f850f2600080fd07c226044d989d50b3e0f441e4848d16250f2600088b90b7a0dd42f6842301fa0a7c19d87130e3602641e443cb8b52174a14fc551142e16fc14f433981fa0c942cf860d0eca1c645898375072e0e2430e8339235e0f3c30580fd0c1a1d9439983250796104a207c5e10c9e42621e7c4230caa3ba219ccf4523fe0cdc19c8f4f002e01841df809d19450f2e0a38f0a86e712b44d14323862e00044c04317884625c418b8945032e242c190c2fd20550c5e00085dd130107b62df81ec8003104419080fd081e0c942cf800109360f3c2f98423095e040484184c30cce142430e894d26a622640f5832306e60c5c34e875d0c1a194c3288ee686470004261842308220c84257810101fa103c192849b079e17cc841861d0c1611dc98e833706461bf43b1860d0f0a194c42b92fb01062f22191c001098610444a68323135a16fc2118321095e04041e7849b0be611bc177840f01fa3dd41e5913b09fe4bda191c51b0646103a28dd08100011046211800109360f3c19080fd081e0c942f984af0202420c261861d0bea42043f687f125f224447c08fed1132028c097875f21ea26b48ff93070822215c3ca8083169e05740b18b9d16f205ec083441183321ce2207c00109360f3c2f98423064212bc0809083098625aa113c22712c50f3e00084bb0002130c4d0432381fa108c2a883210002126c2f985ed21461d7439a877b08610c8600084c313150b164a8935f122d083e10780b1041509664a6935f1221089e9af893a81cf112408040018846039c42e862300022534113895907e2222417b84830489089e073800110ba108c8878101129a16e431180fd0c3a182c2fa85ed044e169c1f0848f23860dfc44489570762452422083ef063e47fc3cf8fc50e5e258c20785bf0a9a039497b8fa4844f039c000885d0846443c080894d0b72188c07e861d0be62514192822704b2255c2628477249e0e1444480a30132324212cc945084603f42f68258844f0004073894510ba108c8878101129a16e431180fd0bda089c262895704b311041f78fc512c616fc2468728844f039c000885d084625344a2837501fa0c942cf85b90c46199c284861d0c164c7419b825910a61e1489d82470eba05c476288890d3a089c885425983f6020c97d8be883fb1d9c795874f0ca202563b1860c8003108c887885d0202188c33380fd0a12187430585f50bda4be49a982570f421e7c3ce8763000240a47f983890b3e0c943b390a30c1a1b8c3c2854f03fa025448889a1135a215c9c885bf0a8a265c3ca91ff098a020c5f440958d920dd404c8095079e3e1443441fd8cce2264422848d03f9095e7c69149110500069a98423221e217408086230cce03f4284860b0ec6) (ReplayFast.packedGroup 6 0xafc445885515b62b7c18782d712ea088456e86050b2a0b5c41085f90be2197c5738655106e23fc90190ce92eb2b742fc85f1253a289c101865f15ce19544364855835e2152445c2bf0a22222c0d78a169117144428a8719038216543028ae106062b7c16b8ab3203a29040aa8a7b027a168452e42bf857e144428a87190382222c570871906012086137921d24590afe2f885f90cbe144438c82bf12ea065c41042bf8a22145438c81c1057e0c04570488b92c606bc445429f853e27524baca15127e06bc45b496f957a2acc29b8ac692a3281c24489d492772c5c28c8ad292432b542038a58922f28bc51a840714391d5e3ab8ac690bf250442ec8b905ca25a242ac511142d20864e781af12411fbe43782df12d11f6e001808a8f9b078c22047318a1e145439847398b2a160c7e7473780c2017c22047198e6e1f3438c85950c0a143c2c185f1050e449c10e89010e7225a23e6c5f90c0a1e043c2c30305551e06288851524091dee0ee81ba8e7f0dc42ea47378c0a0c3c3af85f10e320a1c39f87368e33143c28a871903be091c0d2445b86f2116a38cc7710b16160c3b081e10e311dc62fc85f10cbd1d96564851915c51d862c585830ba91d7e2888515240a45c23abd21915611cfe7c38a5e8e731cfc43782db159d1cde3ab89010c0a1cdc2f887388eaf17c481b8aff14311cfe508819110dd1ce691882888e6f45c40ee8ff48e671444289927a8e63077c0d2472d95ae146458e472b83a64242394c27304ea39fa350c6a114091c6e32482ff0aad1c662ec871786e21102389c8ff01d2274a36fc6df09ea13cc7a846df9ca613bc72746d3920203a44ea46cb8b1216442ea46c18d121ac608089c48d4304044e3469da51e12244df414f8d66053a0dbc01d036e0d2a332c2e10f91196631b91b28c9f15ac2b680688c67170c31f933a8c4f15749a04625805a498a30ec03d008210ea30dcfe50cde000430483fb239a007a2f2c2f72215177604680910b5249522d0c0d121e515de17a82f7110115ce7808be1028e34a2243c2df010642e413c435f890e1b7a11cd01925e608e213fc2551f2109e616f90c6841f3c2c68f84071e2d082e3ce8f6f0f3e1b843d086cb0ec616840f4825305b618540c8831b1f9a082c13c820f04fe14841af81d520c515c61bb90ba846316dc118455789921a122aac2cd0615154e09d8bd28a8b027484e90e88a732f7c26e8be28a3b03a469d434d86d20d3228dc62b0cf11296319873688b712e422d449f83d6409a220c5110a1e15ba211c62d098219e2118c2e51c3e06bc7ee8230883f09ac0fa82d8882700048d143d3999e33441158bfe879f185c074827e878f03d490f9154867317047ac432181d2335218bc25f21410a36037801e840b19bc996417980020a1a07ec00104be0a3419c40cd85fa4602000c0010bda03340bc851b08aa10542a940cd800203f41e78423019a25340cb936d122105be17e8fb482db34742048f0881fb08141e78423000217b407e810102de24dc390895881fb00042f6869505fa00042f691dd0846104c2de85ed00020f3c0bc84152006135c26680fd08820fbc24d849f0d2a0b8c3138963120e026407f90f902da1cec19d86c921c20c5a102c423079e05e422083ef082a189c00080fd0be217b43358197040a0404252849f2006170426683d3082624ec04c85bd03d60f1c485831708560cec858841f072e456439d420588460f3c0bc844107de000407e85ed02de0c8424f849b04090c8619084c704090c8619089f88a370f4c0b7449f8b6a3f120b7c0010bda0f3c0bc83ef0846110407e80cd082605bc4888907097e16f40f582eb1f8a24ec2e191b312560f2c42f9318884308ec187416f819a0f3c0bc8423032e253417880ff013212fc210816f0e7d0c5e00085c10be217b40fe854d062e0624215417987a60f3c000842302f24ab420741798002127c1e983cf084603f42f685c127663fec08091dd0a36065c3ed87d7125605e4488451ba10a25344ac934906f21d3c364818f21b6275c429449f87a6104a207c40f124d104e1e780010846220c0cb92ad1111103e0cb8956881700dc3e643d387a64e7400043d58b82401a1e9c2fd000108ce119845e879f00041e7936d123d0f3e066895304aa228417284230c5207ac1e7800101fa182c2f6898b0b7a02647ed89cd0b8642dc8d9849b099226fc4dd91670d6105e62568178879f271406689530002262c9b6891f0df222821e3c5090b3e4ee4839417985d60de41e581790dfa1d3c1e3417982f202642de837905d607ac33586d10d92063c871823921b6071c1ea89b687970de47c786b71fe63dbc1e3c45f0bd23f4a1a2c2cd23c50ce61a2931284671d4c0b7c6bf02dd03369568001800203344ea41fd8b7e47d20f6c099264612e471a40cd800226cc000842301fa182c0f6907b13fe0fc425c837903fa26042d388b9019a0404073847b26921d3c3a686c9031e1cbc86d886f08160f4497b831f09261caa066c001117203f421181ed13fe12e40fe898106f241ec30e861b07c20f1c3a780cd031e21bc97b82470b7e176c8558fd6831f142432c40cd800222e404c81ed13fe12e407e8423078e1d3c364910d06761d4c35f876d0b7a03342f985ed031e16fc50b83cb0c4a47cc29d8437128206b407c816f05c634b20c7c0011172))) (q (q (ReplayFast.packedGroup 6 0x181428785150be20a348b0828b0eae13ec3b2ca5f11d60c0c2fc858b0d020afc02d831f14c619dc5388b348eaf01b4052817f0b16160c0328a450ba50a3603a80a524760a3232bc06d0c0a17c4913828700ea01b432b80a500260234095858b0a1e14548b0857b02fd195e09586050a1e14542f8843b01e62acc146d235148602b4577406d80da196c548406d80ea196c02d831f0a1e144428a806d157e195c146843b007e010451e80ab156a45842e8875712de206a32bc65b00da2afc03a80d32572195c561406d80ea196c036465794ae052c55c406d815a01b451e443b8052145428987d480eb01d421d80b1014e290c052909d152d10ee21d85d1123606c432d80a50ebe06f43b288210bf217c43308657156d20863af81bd0bf217442f88661123606c44108aff0a1e144449a8939124a24ec53d46578a222b04563896f0cae24e2410c9cf0ebe17e42e885f10cc2246c0d88aff124a28fc4eb47658ebe06f42e8891b036220844908a150bf217c4330850f0a221d945428a8f10aa217456447658bf217c43308765122d24863af81bd060625ea3b2c05b063e143c14b8ae515d61d9420d865713c9246e2fc860312da10da48cc05b0a1e248420380e714e6294c28c89e4922f2bec14b8ae6917b016c2f885f90cc2143c28888bd124224cc8b28917166d22f630285f10516143c2888919123622f449d920c9267016c20380e714a6249248bc5191265217602d831f0a321d94903829714f11cce39985d2887701d405380b31492029484e8aa480eb10ec5188991146602b450d843b146221744c9805b063e28e450f85f90c0614442898a35086a106493b8a3b144201d448b89b49327196c51180a509fa28cc0568a1b213a28824c8c1b112db0da4908485d887628c432d8a230a22144c7fe834a8877287c21d8a2110ba058c50d485d8cb647ac511443b8876217451980b914521e045138a1d143e016c18f86050be2273c515875f122e28941458275245d217642e8a1b2586288242eca390876287402d8a1f0cb6288c18f85930b0602b40558a33145213f42e88a3b10ba264c4c883b9146e25b428c89cf144925b602d84090a1e2704245896c9327174451d8a1d0bf218142f880652422273c515828b0cc228d49458a249323196c51180a5249110ee50f843b10bb106c51a443b887628cc0568a09143510ee32d8a231412286c0558a2910ba174451d8a1b067617e4301850f0a22126c1e2843b1322264c2a88771132928fe0959282941301d4510485d94c228e232dc0af0cb602a450d90971589196e32d806d14fd196e28a885d0a224814054806d14962a64523805b10ba174452885150a1e458451f85190bf214442f88a410a6e2b3432d8a08959b17443288a509593195c504493b80b60c7c49d85370ec92a66288851317f5217642e9173153129162fc85f114892af632a8a0495772ccc09f8a6a936b17e42f889b50cb626e2559d161050d2a8e555814515392a6605a80af14512a5601c803715c92a3652e8b249503048457d4a7f816e2ee253ec9c30aa22702473c10111cd29ee59b8ad9165125ee56e897b15e929de287851521a6069a53ac4ef14092996094817e8d0717e42c583030d05298627e86ac94bb2ccc20d8a8894b318142f882891599291632f8a2f8b16160c3e685d88d8b1b1459783bf164d275e54689d7082e106454049d79646107454249a3825244ba02dc05b13460db490949d394ae2b0c0a48a229347016c909836f12ab162c2c185d28d8b0f041e28b2080b72a8c3628abb00b64b7c532494b8bf2180c01e8041086d1f5601d91028fa7030c0bf46c580b6299491886c48f0b0e9c24c46c792c6255419f894a8d8b29fc02d8a6502aa2a8c03a8a448d5b04ac95d46a7a656022a226c3a725910d36061808b0026464203ac03b00e906c628885130699060622680e708a1016e353818100b6162c2c186ad163a052c5824181836228bc0618af701ca17e4302850f0a2a17c4869817f1fea04a4571828914fe45c458d865f034e0a5c32a81808d5b13fc2ec405b95ee047428885150d4e016c9028ae2851b1454289802905191a9e55d813d160906c60a38b0480b7274c4d181ad0bf218142f88a1500b606c432e87d30f0a2c7c2c585830a221f5449c8537162e174c1b4902c83032b4430285f114ca0a2c0c041b195a217e430285f1025604a43308a65051645c40c0c2751185016e0f185f90be2016c0328a5880b7016c53a85d1007601045308b19148a1ab458b405b94ba28545688181165603240e4805b06e20dac58c8b17163613bc3628a2f036202b491d8a44836300dc3538745131e1b1c0d846c5806e463c4eb86c50e8a263c0d8c33f036129d60f180c90b06467c2204a5d83c617e42f8835314b3197c2204a15848e1cc24ebc0b3014e2c64522803b1f1501b603680a50139274e1498303161d273e30285f1051248da4d1c65516351f4e2888053008229843e987cd162e14dc58f485d815202d4521471983ba1c5a15fc2bf0e32217415f82e30b2a1814168497b853229f215fc2bf0e331c644a041bd8a2214540ed81bc9043208455b407580561454289807501a6007a4bac1dd0379222e48082dd12d10afe15f88b890ab29ec5478537150120de54a8a75052e2a62410ca7715650afe28885150e3207042ca86050b06) (ReplayFast.packedGroup 6 0x1762371c37d06391a4e04780910cd3004c895461585f6417a28fc06f0265064e0c9882d103a186428f88390c2718dc32f451f904e20b40c9881d0cc6148440286190a9e197c31e87d70b66147c3d0876d20ca1ef2290c6190c76197a0c9c1931059145e31d91348327145c0c988268a3f13047c6419383261f5c28f86130fed147e2cf8027004a14843de875d0e6a120684d90648327008401287f709021b8c405875d0f321cd40c98839098e0bf488241938cc6153c31e865f0f7a1e3419d86930326201228bc827105a1f8c1f087bd1472202c28b874b107218ac24d91490f421fac3b1880b0cd20094013837909aa063c87f87b50f8e091c30a85db0a9e147a3a5c4c90fd62014318874b035e4db43eb45178a2e4b4c41c45178f7a28e440585171476201487f8027004641bc69a8f8723fe12ec6984a3b94761ef251cca391072470c4028a3b8d261e843b687eb21363d8a51cc4c725a5193e8da8f68800b0014327461b800a186a1a2c0050689279e00289e68bcf00142f34a31800a3fb2516c00525d90f7600283dc945700147f84a29800a414a383c0050e0d289e00292a2944b001481f4a21800a478250fc005155d287600291d49437001489e4a0f800a3f52504c00521192796002901e843f001410f407f800a01fa121c00504851aee00286ba938300147ae471f800a1c7a4dcc0052059264e0028f60932300147f74973800a3faa4b6c0051fc924ee0028f5a923300147cc401f800a007a034c00500d123fe1c68b7e90db17f432f4855a5be20ee84f85fd21ed20be10181ff168920a610181ff17651e6e11081f303e204ca1c3c79b05e60bb4482407d80fa0e1a412c1bf03ba198a13fc2e704fd0e5e2c883968fbf091c88d473d89521cf23dbc0010fbd0f2e17583ca8817009420542c582020b1203dc07b0f6d208609492488903167c240481f896a4372252c2e5094909ee30b827a902f132c42a45578c82155a0b7c64302dd203600090ce8ff3000486147f380024452144c0010511187e000861e8fdb00048be47e98c7e4eda3f2c4bf22ad1f7e12e93028fb34a947cd43ed8b4e0fb213dc25304f51f4630b91448c2318448914703804e1c0a389c001248d1b7610a92bc8d6323fc389886d19d2283a212c6b114090fce1f98425221a1b2439d43a9838e1b741d447cf808200f41fa877e8f9303a494a47c596f20e3c6cc47bf808200f41fa92a88f77056c0ab8c2a8ecf1d9c8db860c8f6f00140fa90348517000414547838f062fc41ac8bea8f070d5c1b08bec8eef169c3138e5d0a2240ec56591df0052343c7d191e88e9315843c1448593f612144bf470b8552446415646a99a56302c0b18cb08ccf02ac0588b548ccb046408b8ef0848b01bc985917680b3086c1108185034d015e2d28563258900be90282ae805b3cbc5f0838d1e4900ae86d908b262100a62d385bf07be00262af85d2800b25cc00240078b360ed2002c0050f9200242d38581005e14ac014802d0f160914015800710761edc8e982db0fbd00ae014802d0f1609149b687bb104a24643f440078fb2016400381b91cba00bc2958029005a1e2c3df87b7103e396c4144005905e1f24333936d005200b43c586a92766199401582b7000900ae01587cf0fa21f149784005800a015c084802b1a1635ec07487cf01fe1fca332c6650f6d1aa6354802b10421fe449d80e704ee344a354c821005600bc7678d0b1daa101c3fc4667848a20ea330c13b170908c60f582308b4703a424484491a750f261af8749269101d603a8c8d19220ef46454245848a1f943fc83c906ea1fb21e4c029005a0f243c587b6879309143f285a3064a167c1e487bf0b76199c0f387770d521bf43858f690f9219844c987d925ba1f7a2d1c2450fca1efc40b87b703ce168c4064817805a00a43c5480d92da0f243df85bb0cce1ddc3d0882f0c461efc8a484c30fd90f26284850b103e264441442458f7e00bc2d380090fda205c417905d0792188c23c87f9101a0fc417b8244936b09dc13a8bc68c4f16fc31349918b4a26424c9c02b005a00047be4991805a00bc910492184a224823e2c0e90f8925ee000865c92e700ac016828492db00bc295881e927700ac01680e719e239f41398e74902f20bc34488169267169429949218a12411a48cc1912565245e1018e6c917b388413b8e3090bb39249978cde90ab19048b44837867e3f22410c7d90f920adc417481b8c2642623eac6490002097410246618002397a32bd1870a8600740dd43a9845608f2146c211217d0a1e24c90af092501d603a8f41077e3cf203ac3c507823ce2036c0750b26180c036828d050e264427e84ff08de275c1d485d107c202ec83386568753016c2f886030bf2197c21b850f15fe26e44f2832507c225ca143c075051a0a1c96483a724a6198432b80a50116162c1d4869c8cc301d41468287014a022c009929b00da143c28a91610ba21d7c0de891b232206c441b88bc850f1f54146806d00ea17e4302850f0a2a17c448d81b1100e2ccc5928a5d103645842e882870cc22cec91389191459206e03680a50b06165410e86050be24e2c1448a768d3b1a749ac47d5851a1e1403a465795e202ac526428d80ea0a3432b475785a204da32bc0a500b60c7c2c986030b060ec405d917708ea419c59680ad14990a3632b806d00ea)) (q (ReplayFast.packedGroup 6 0x1e445c1814919712fe652281aa831300540c48f9497e33dfc85f82d497df310c1158dd297db034c8a64b8d848647ea5b9c95b05ba23da58bc98b09062682587c2fb0d0d2c1e58b8b0e816b02d45834ae795ce2dcc6ac4ae7971a050409e8ae7167d2e366ab92af14b92c5e58b8c1d1af12d9e6628b8d1b6d17c62f88b6697d72ad42ce4b47816602e40568b4697d3119438a423985e208e25d4c14b176e36c2575c69d12b919863308dac8be32ea467f827119cd01fe2f886050c0601fa3c8c79100aa050c5ad40b5816a2baa5f3c14902962e225f0c5af04412bc65788db697bb072474e4bd99a9a30ec0b08e0097ab0b6c4344ba19742053471c4bbf972a36ea598cb311b692ee60f090b480ab01546dd4bb7827e051466045438a860aba5cecd5f02c2314a589c0191625001e2c48006972b2e545ce8df6973705345c14b95828a2e6a5b7c14502862f522a6cb6f1729062e2a692db03163e5a5c6c13b17192de65bc8c129767160c2c983b09763160c2c983b8948b0a245228284944f393c78a814117e525b6302860312d9042e513828881a303440854ba996ce09dc1398e6295df00d4577495d92ba354202ac7911991012e0258055269e32e2330c66119792e965c3813b197d2dbe5b78bdd0276348a5cec14317112e6e0a08b90973304ec09f8bee972f160c2ca8222830f44840c3828f055d084610882170b392dae5b58b9717ba05145fc4b978282050c78f4b6b975239040a68e5896bb161c86f45818b024df238acb6b172e1c545ae814d19bd2dae5cc8141027a05145b54b9997b204fc0a18b628e2b052c38a8ba4972f2e6438a8cd4972b3904671814717512de609d813f16a92d9e7328eb104ea34025b2cd7b1d9a0a64745421984324a1a45ec8bd199a334c1388cd496bf2d945af8d1b04ea39ea5b2cb5f04e609c46774b5f9ce6344413b8ed296a300e401b803318c92d3e011802700422d9a057c0af169d2bbe01c8aee815f02d40574b4f815e02e40588ba0804b008c012802116bd2d165a28edd1b1e0a5c74f4b45968a35fc1498d6e968b0a5414c8e8e96570a5414c8e90934b26945954b358046009c69743238b120c8a4b6c0e312d92c8601a8b20966330e40aa8d4a965f057460b4b27806a2c9a595cdb3185a05846a04b2982ae05647034b27807200dc6b64b21806e00cc60d4b1f807e076c03448bd917a09cc13a8e22963b00cc6144b1b9bb205846a14a6389ca298a571c1d715c526964d2815b02ae305a58cc19f050902de0ef8284815f2c6405780b7177d2c665ca80b31c592c1e5838c47014e2e52054c0a9163202cc0568b4296332e840538c4e815302bc05b80a916a125ee31e897a962f05540ac8c6e962706941454b0f988e35540b18e2e960f02bc0548b46960b0a5c9224af783a6047457b41138236044a57dcbfd197205546534af7a21208f257ac3571e990d9e020836700d12bc661d81551a992bbe0198c2495d702ac0588b4295cf05740aa8cb695cb05545c04113823e044c6ae4115822a048c6594ae386ca48e2251c17922c2085400a926e86e7128c1b94ae18b06164c1da428380020a0c3044adf95be3acc0e68e7695bf073c0e98e6a95b309cc13b8e7095af073c93f404b80aa05040254ad38c8a10da14dc2b7035e0a6a02ac055198126966a48db302aa30da4a4cc2d1a82058c6de4895934a252444a84a5121d2b461c7838d191d2b3e6368b4702923012417c82f18d62d1c1038c58959b189c4b14239835e12fc19f8238959303fc6b549738c2e44ca374c0010a22191c8d445ad92e63f8a2bec50f0b5a167211cc0990b7a406411c86e90afa2cc2562c1190836114255fc117019e09cc0754ab5830a068a559c3ab22ed2abe063836d24d52a968cd91d69533185c2bf4a97986236b40aa8d42951f006400981f8950b36747b8842294ff3a0c77082751a51206e246881a93eb330c6d9813b171525766dd8155187d21366f58ccb04ea371225ac253109912764ae849d13c612d44fa4a799726386c0a48cca890f122c0bb848694ef00f401f82a894e712b48af4a51807e077403442c782ee488c163464fa362198a1afc35f064a193a414c82914a129c60a3814119c1245e8f7891703fe081c5e24917922e2eda51dcff91a551c8e04c87228aa7154c71b8b9a8aa7154c09e8a3a94c713d42798f5294c3469c87b4a5d97b6348409d8e3e94a73c3469084071e311466103851910cd294673d820117a927761008bd6905f20bc62d82011695257625784a909462772481c027004a00845d842e985d22574765893085d3240c17682e910fd0a6e317829a949b12bc28d879d1ede36724ccc4ad09522662525c017003a07e2524cd5302aa3102426c2511099291e73c8ecd04ea345a2a9c5531a2d291613081a4948705f40bd80050cc5290617d8556947f4f140d2453d8b6e14f251ecd2104ea3a0251dccd702822d9251cc147172d20e62569370905b15647bd482783de4a9a40ec36f06330c6419a48058fe605e413081b88fef0e941984213818e084c3f5d25525091f8e01080b12019060608c8359083606023ebc5870b1e0e8492a92708f8f143c30c86088cbb0bb48a3463983be05e22adc6390ab6186432e47b592ca445c45a47998d1226ba28dc5b30a351d760929244836b06d42b0935a8e9726e42ec47358b4a) (ReplayFast.packedGroup 6 0x16ac5f54e35825649626e2c4e109de3bca41bc631106d110e21e8442959b0cec19f8acc99d333a44f84d9592021a2447e447f88fe27ea253c68913da259431684a71b2936260a38f18883b10746e288d2883b0b8416e8852882f105c20e8d889c5b4a5c79b4e23811e1d6c0484e21978e4b5c7184dad8c5a36b270fc31b1355380e1f085a7076d38062e886629b5b18bc6d649bb92020b8443748ef91c20b8442b486191de0b8443043d781660f5a207c9ed081e26ea205c35d0815374e12e828a9b8b0b7416f88489b5b188c4924d9993a24d7c48f498d91064d7c45a425984b226ba489c9b1131a065c4894d8384a6360a3a4c06913721d226c3cf111e1e10646c34d9591fa22d416e82ec9b0703a48dc4ba7850e11c25d2cba51b5d2db6048808b15c646541cf85a700e60ec2538c4b71c951e3e2df864a8cbb295455c42ed85da19743c74a3d947a3b6252eca5d14e22e9c09e8b6c9403280c2ad8a00831b07d4135818c9aff08b41178e889af3000499f82889adf30bc6ec4d6d8cde161c2c7837f261d35666d981651a81355e4c184491329355608a811319b91fb60c287ec98b7091c8364b1180022f045884ae180b60c7c5704a1d943a11d25b1cb63089243ba5b1d3b113a12626011802116c5110e4c4844313052eb63028731051526d65b189b5175923b670288e998b630fa472c8e5089210f447648e591ca110c4744a6380b60c7c5d844bd897a35521c3c4f3070d12f653184bc9aab298c72a84e11c9935360f08bf89a9721bc344886a9a8b159c2b28068833b06746dc4d43987a380c0b08d4e970b173c2e480be96832d0405580a717092d0661880b116810a3e7fb828e9a63056c6dd46c18d8236f2691c55d0ef51c4e2c0821b0b5241b4389828f030641247fb41b38bf6181c0d94ce38c7a197c2fa82ae99a30dbc5284ca38232047c0928cac9743097414449e39d7a31fc1158e9a938f381c0ad8c408d832ca46a9815f1a9112f627784dd1ca10e1e2778db6833b380c0ad8c3c8333066466884aa8333134c5d089e309a6067472b84bd243e0e1c25e80d31e3a04c4975801f22f6066402e8ca2897b338c78e43879e3a2fb469141998332104a0cec9e309a6334469883870d3a04c409792eb06fe007c4a884130332067425e917b00ca017419a808b248112f612f909f0d8228121c3c4d3243e271c25e814b070d34c6668897896af07c47f34ae5974e2b945ab4d2f991236540aa8e44945716fc19585da93c7334425589e309a62e82107ca2b051105b60b6820e9a4705045fb49e399a2278c4d491311f11278e66884d32276344c25589c79e3a38fc90f813f1a4126a65028101138d12ae25589e3097e26a262cc86505be256a5cecc59173a390a68dd21f0e29346643282e111ed0f0e31e83c292f325e424689c49a2b018c8974d1391ee219416d895a82db05b420184051a310eb61d68f2299ff0a5c7564cf384322b8e0638cf3259127765718e7d13ba3ae2679d0bf056133c62fb8601055933be6d382991d5533a634489ec86174af41854ce785da3f4a671c4bd027a34fa670c2dd1299337e0639176978300048d44ae395c62f041038e68976b3b5474b82971b112b8e10181ff1769249e0928ae29147249c21e891e913f17ec157489d913a112421e88a2913b227c221889c99af40f43314cd585de0bd4483429f853e2862668c4d309b1333e17782f71111329e9d088888dbf13cc59944e5994e1b7a26cc4d909c932de1f283df00d1329603293bc89cb329426e84e51ca532ce0f7801e994f13ac27684e71c99327e069903889b3136464f4ca59eaa13cc72b4ca39cae05045d0929b17ed327e27384ed1ca92c6e2b58b1a992331540b08d6096f32de46294c8f85621762252c689094907f632281fc991b32346de4c2f991e08a41168c2e991f30dc1158dca991b332c09d8b9298db274434489d49467016c1c8838b146531962c58583145e174a62ec5c125e9316e0b08d509867351461981551b5d271e36089c698b331640ab8155190d31666c9815b185112964b489011172250450b82b7094930ee2d38c3a98a3132c969445787e2115a627c5870b1e1762623c5a70bb1310e1cd85d898770eec2ec465d9ee21972597c01527291f4612887d09637158c95b800494932c6c6184949929229240ac8b2e8ed31da42494c2b81b24532612c3f51eed2b5e6c18d58958b047456b4999895e2662553c35915891fde25c8aa68caf078c32b43cb89720f2a08dc12b0fa5045608d81148faf0db43fb41c58b2e1f5a0cac1c503290df61be937a8fd316f43f443a9806e0ea260ec7d506012f3683e8373895e0dca0d9c1b3055d24fe49f88a08d4300e40198c94858b281416286a0973311fc82c49ef968605245ff49d9852a0a4c6b9493f915a11ec454479186ae3f0225ece3f1cae052c67043879a42051469f42e5870e12f44b382e5127d12f61c388b6896f2e643c844b393de12f425b84b3132912f64cf84bd13b12ede5e6838f07223b925d4d1fd216a0aaa5d0cdf91b7a051470d4b6f96de33245db8cb896df2dbc5d4813d1b752dbe5b78cd5176e347a5b7cba91bed2a7e54f81451559098684a81c104c205e2513ca2716de2e82605c2cb060130160ef8bf897074af438a4b699a3e34541388cf2943f287c563479196d2050c699405580aa))))) (q (q (q (ReplayFast.packedGroup 6 0x109443a8ca7033617c468388e51f59066e0cd8e91045631d20cdcaef065602ac609819b19350cae676901704820d5436c8d331e76367c7a486af0e52465a147c5db2312176210fcffd165e19bc95d80cb2496329492185d514c610ac3b792a503f1066e39488e481cf0c3c0c484a7043e030c532899b173e1184073915324de005c2d383071d0a10dc26940e78312129c10f830f018605fc1cf899b022229948b98ffd21a60c1c73a85db25ea20c42df832b060215bc148852703360a3c5908be71352365463684ef01d2111c0738b351a06344460780ab20ed2f9e74589a91b2a31b40748d05182208ac67d4b9fa03635b46424b0394ea2f624cdcffd24b6321443bc3a71335216642c88e505c2393c2f8421f894e0e7c735821f083a21dc57acdf31bea29d632a8a7494e32f9c6604877843e129c1cf9097083a37d420e8dd71cd619545028d4b1b2a393c8fe88768e27201c6fb421f8b024bd418790d30b02087c2d484a7073e062433780cb00f21c4c43bce8b135231b46ca80e910ee222c736868912c921de6eb8cf7045630222a1cca52575129e253851f01be0034187929d01862994597818908da434c33792330a8608642df8877060d150e0c4830f094e4a7428f90d301be030c5328b2f08d63f5c1838c5b09a621dc1808e3f0a862b4a4b6c5a72689129e187818908ca0e7c253841d11bf201c4d48c6d1a3e03a46ca479b8bb2176c2df856e894f129c2d1c58125ed129e187818921a611947fe839f0e0e086c2d4879b0032069c06f830720920fac4d484a71b2a31b42d18a18896f29c425b8cdb02922e7a1b1c36306c22bd2468c1e11ef606a20e6c1d3039a39ba461c1771b612306069851e90ef0fac26945ab9bde330c0a38b8a896b03249c5440b9bea0ee66dc8141171d06260c481370772102c23f84cd2542134223fc3030095102e1dc82c70312093409b840b06122994123841d08fe19b467882e5160511fe123824d0116005422580910b4e495424985110d061d7c40388c088170c0c20543b9831209349c58247008e04dc2498b94858f1704268418983120ee41878307058e032c268867f188d0fae18081bb0c920aba0c4c18907720b1e09b8d3083130c3c7fe90d309a219b465f83b903124db42e082810b4e11042ec81371cd610746eb8df50caa281423f8df7073616ac2ce81e5058e237c43b88c30df22342163cdbf1cd6393c25a8275058e21421dcc189026e13441dc849507d625b402a80cb18b925b64b683eb83120ee424a84d1026e32fc02a8ffd07d6317265fd38b061d0ee60c485af0b022d7424983b90ede41b24b6c05d01ed1dbe10d876f04410e7e913830e8313062474c84d10cda0c3c18390d324de0bf433f80150372434c93780150346030c85f915324a61074249880716160e7c43a457da17e0a042208b6c8817124c5b7418989a219b4187830721a6030c33f8189011a005403980710afa069c8b74189861e030c268830714ca19fc74c8493026e32fc18780c302fe013c044896d0b5e0444183917305fa07ec3368c5d05020e941098189100e376c6648c3f1c2a370c7058dcf0e5202ac2054e9982360c3a74bcab51fbe06aa747ce4d037139ae7358de09a63125423e841d1bed314e6988c52886f10dc71fc64906011d0e1b087431c7d3a2e73988ac85cb0ba4172868910bd3a2672681ba9cdb39b45b94e858bb617641b585bf069532fe6f48de1029632fa6a0c1f1217d2d966a08b651b0a0a5c749413b827636e2741c63b0f2610da432cd4b10c939f668c8d4b05c2365273dc27510e1230646084a51b2a0b9453f4e758b1240c2739c8b50d1222e2738ce4f1a9539b616e8d949cd317642ed85bf271938ce27a84f31c1d2f760eb8bdc979f031473441439c66050c5e74e6b970e051c65f41d183ae07447374d4196ca0a541498d6896e335040a08b709cd30a34987428f8b520a3c10e404781ee03d402e80469c632f4c0a48d16918323041748a7e96572cac4ec8d809c43342c5e381491dad2fde69f814717ed36be0a1813f167d33d685692bf0381263645c898d11111fae06387ea941f10d472b8607141d2d6e0a68b5a947338849868a389273188c3178938995b36bc0a08b86853332b467a82991a1928e651c8e308e1719243854d1d824a047468e4e5f823a397a0c4d0ad212a0622732d2150431398e0198e62822b10cc21a86450695044e08a81129cc708b48524e5f822e32ba670c5931ad92e3667088e0860b2e3418248759a3e3b5c39488749caf17b42f984349aab3d4469b84071e7d2efe6f48b87029232fa49cc62b12710d561aa83591e852e6e48f848312552e565df8b95173636c2654c36106ae3d220a2cca9028a04fc6574ca9a75e362a089c1131aaa0464654413b998e04ec5c74db79b6e37ca4a7c3611cad244e489894e9cb30d641ae8f389caf0d747834e53806a00cc6104e5186c20d6c7844037806e00cc63048c1940a23e4460935f119d2b6659e8ab8947328e4669427195b233ac1388d0c9c9f26d41008dbe9c9b060c0c44e4b83c2068a6dbcdb7027a3312724c7291a3d390e4508883032e2222473c8e71409390674c8f01045e31f271fc36108a121d60b6902310e90ea605583a89c73347413a8e7c9c6f3c6420d8d8c851b0314146919497d704ac85340598b5e01622d5d1b103c2) (q (ReplayFast.packedGroup 6 0x48402384130dba0c3a090c06100de011c8478137026645cc00681990faa0b141808533173903565ff8147168501fe29b880080c30c24187824b10ea011c13780610ce619b433e816f01aa2e54293807f0506102c0908185100a19542e886d7057a1bd43aa868a81ab011c000866d0cfa035417d867f049a091c84e83d90642092409b931d165e2dac51384cb1f7a151c1a884e5140a31643298c711da20efc44a4061861e21d40a18b950a4e205403081858816066c55e40618496091c2e785d1075e441c0c280610925205602387f302f2097c180414381a60f6409c832104922dac2728a050ca619440a18ef0902728144098551102921d6025927d0e290f661ec908e90b34aec2ec444180a6014422047af809e03c2385c25d1f6a1c2c154476f9d42364414b8ede8eb70064078442f885e10a43fc47398b8e3d5a39ac30106191c4e2e087348e17191c967828a8e0b169c621859c8daf075c0e481cf1cc10db612685910b1226e46a285d306da3dea36ac3611cb11a0e65b8e748baf2504344893c8a672544244851d9b32254a224c5910b32162464f444383a608fc82b82b887a7134460e84d2875f0e8c24c412182421472182c6f10db608fa079c4431aad01fe230849280c319bc23191e8808f03cc02386050b2a01fc16b8305260a162c2c192bd0a22143c94d805f00c215bc2eb4305808e021e2c58739048e48548364047889203cc03f804705f63dfc5f880872391011e0798305008e046c89d43058daa1a0c0798305074e112403f9193075e03142258bf1060636dc4d484f5117a36521d7c6d50d0603cc18283af074e0eac224807f228219c48b98e751cd2323c2ed82d70b7e2ee42fa89a90a660f4c7fe90d30add1b56224807f22820c1434180f313520e9c8c9824719ea45cc6368be71b2a03a42778cc48d5f4c2418743d39d1631b46ca817701d20f4a182c4990d05021e030804d00ba021c06183048d07112403f91430d0611242be46ab9efe4722341c44900fe450c079844900fe299c4c984d08cbb4c24186457d89a23094269452f8bb24bd42d392fa856319c49828cdf03e20ac2224c07f01e614bc94e92ab018635049949173273e0ce4268842b0b7e425494e824701de05c44d48be718da15f4224904d142515f67458be718da11244d785e5143115ce17d83088a5f03cc89d92bd061d0e1e2c0821b16ba1b540d340f381e60e1c8a1807e81e70e1c03f852f0ae612d409580f3257609b473a82d68ae701fc1c3919316ae14bc86981a3228206e42b982d3060e17d4126837b14ca15f22b9c38700fe2d5c181919321a6068c2b989a88afb26a47358d430caa2c0c73e8d951a9617445b28dbf03224a3449a45739cfa375c7388d948a5f0e1c205807f16ae149c32a8a051cfa230a293ccad1bc1147608b81251ab913c632a8e18894b13c45118ab9028e295a223d20913a50f662329280870f49f468d90d301de01fc5ab83d923ee111c126901d14ca10040dc83872542201c2b984a5094f362c0b08c7c894b34645b18cef16c6247c28e88c4870f01fc5ab80ef070d111e1ec830688030aa48fc81ba87b301fc5ab8d1b01de0bec1c3ce7d11bd0c862e385cd0fb109262e485cf0fb1070638283d883132de46d789ee82af37bc0ab8db081cf36dc71984ef1b7102162d485c1261e031c124407f8312039c04281c1008e01fc126938b172a118c337841d15b203d424c80190026169c0fc859d23d217040cd89a885cb074432a8eda83a3194c3288ed48383091c03f419b870e102a073d21f010b0624190807f0192299407380850606434c7fe8247261242fc20e819b0b821a0c215419b811600540d193090b4e19bc5cf844d075631945e784d30b7e171c38581bf0a5e0b145b282e5094a100449a408580fe0c840738e6b0192299418190d3048e02149b6902b083a06fc6fa8def16ca195444082eb1209021603f82470642039c73580c902fe0444532830321a63ff40c4866f083a1c4c4c480851bea37bc54e87af0ba247a45c28e8b0caa0b946fd8ab5186a394c148836503a2424a073c07f086e423c190807f01922994597830321a6091c80e841d03463884073819b26da40ac0e0880713b239fc7208e7b1a3d066e0cd8d951c72139c724432180fe06241cf844716de19bc1239309089a169c6db841d0cba2f3c2e089a918da365427a8320888f01fc0c4839f086f091c95e439f97d2012a1aacb6308490cae272842482af055c6a3419b9d160bac4ad40e79c623c0203fc30f1ffa434c0cd818901ce19bc2e0807f018605fc027832b10ee31742be9152865719bc80d8d6d0bba169c38f857c80ff0c1c0c480e703360c3c2658ffd065617049b6867d00fe39d4632842b0931021657a8e6a80ff453c231915121a619bc95d804f022204ac9258ca500fe16741d18b59010a107474b8df510b21092042c3891cd607ec02c9049258e02146eb8c31194e02645c6408583a62d045908b4f202e090436b86ab06aa329c5c6808501320d741ac8c8a86ab37d41ae8df086573ff4195841d0e250cae2e08c5d16ba16a462d876f0196490a10fc0a30eb60282042cc3d010a2e3a0cdc18901ce132c98e830f1ffa0d248f589a301de434c597846508da19bc9b685c1060e06e496d828f2576032c10f8111249632942be8aaf0baa07ec732880715be) (ReplayFast.packedGroup 6 0x9246d9815d186d09264e38e44842f286498d89d48397016c15080d90c3e148c81c419b8176066c4a441c7842e4c220dec2d7036317d4436419b821a486c087418791a2068a093ca1d2001040612881008247097c30d41218c7a061a080c2f30535039e1398af681c712c41f940878c62277a03fcb8316dd01b61778a8480b7016c073880700fd016e0438b3301ce01fc02d802701c6040459d8121244e48c4137806d151200d44938afc8243021c599805b14de101c59d831f17621dc42c5850f0a2a0a048b086510e5a2722080c05b063e021c5d9807f0ee20afa071c0e30202021c0918a371666016c537840716761dc4090865110b5048e03f91530243162c62d40e3810e039c03f81cb01c64e2c53740e3810e038c51b81471615039e073808700b60c7c09040e7810e039c03f85930c06419c80d846f01ae4ca427e83d9146625c2090c3e117650406043812100fd039e043805b063e039c5d9808700b6038c51b80e7165a0e34043807f0202048696f8aaa8203021c599805b14de101c4b840e78ee201fc04385f90b26180c27e900308de2ce464980e70965038e043807f26522aaa03fc7710a22040401f8041088201fc4b7882a80ff04040a1810101c6021c03f83d9033613a43fa4101810e038c3b885110a1e040421b8248820304040438a1e8203021c071877100b60c7c288851302420e245d983df0ba21c641a584370246049c5028101138626140d883130e060cfc32d8327158106c6591865515f1048604380e30ee210dc502897901cf021c599865515f901fe4a587710882010401f803d010e144459d8ae9164a2a3403f40e3810e141c2fc858b07c2038c8d9906701ce021c5858ac307a605045f68a3681cf021c1d740e3810e141c071923112360f9c281877100b60c7c302850f0b06144428a84d5203645ec90f806302f215bc89d910681c7021c28383e107d2140c07180870b26401483383ae81c7021c26a901b22ee111a043c0e301ce14bc04340e7810e038c07387710882010401f803d0bf2180c28785110c3a275c40187fd0ffe20042a884df12dd039e043800b024248ac04380e708ca41a2090c0e3010e1dc42208041007a143c288894b241e1ff44098a7a81c7021c020803d0bf2180c071861d13ae2022071c771010e014c27c8c64810f071c0d88087096a038c0e380870ee216544aa812115fe281427681bc81c7071c0d880e3010e1dc42e887cd06d60a0c25a84e2850717e4301843124ca275c4f041c78ec2021c24987710b16160c2ec871700c6038c0d885930c060a0a0d8c1c701c6021c3b885f90b1618144e7828b0d02297c6ca81b0838f1d840e380870ee214cc15fd0d30e2d071e252808701c6071c15f858b0b0604842e942bf8ee217e42c585d109c61a044d441cb8ee21cda0e3c58b0b0614cc81e85d4837b016c2878b97064210bc2798b37146a146456a41b18ee218144e7828914be239a071c0e3010e1dc402340e381c6181450a81788243021c3c240e381c60c3c0438120824f071c56d81d315b90486095858b0b062162071c0870ee218141448046810f135c04384ff09f2038c2e8812107ce091c4dc873102462bfc09385d10ee2016c013851100da246c3af81b1037a139c4eb81cb13d24d0c8b24121810e13fc09092b909490a0e8bd847681c7021c27f830e810f021c07192df010e13ec2ca860505ae0a0c2998731060605e420e858b0bf21a041a682be81c7038c04384fb14b214cc5d687310ec9038e0718603010e04a42c585f909f6160c141926f002604243998430869b2c3433b8b0081c7021c2ca860501c64ca42478757060614ca071c08709f6038c1a682838b164bda071c6030bf210d42c58681057e1814288851301c610ec1a889d70506265a043c08715c2141429b80e7010f021c2c586050a1e160c28a853322c205e42e98771145e019407b40878242143c28a853322c24af4302828b010d14de23284968a67162c2c185d88a5f013c026817e87b30f6402d44ed9fce1cc2273c7811529071e0e481c715d90c865cb805b0a1e0c8221bc4371582139c561443789da1b7a217c4f316110f66201840914d5048e0918a8115810f4e5518a90875f2c2c561813d14dd0e760f0817886432ac455c8a230a322b1a075c40701d5048e0928123156d0ac68b9894885071b142618a4e83372aec560412194aa2a42073cb3d15210316023806101ce0314090842f0e4210e2062c04701ce018406281218cda48c45b782890bfa181c89f8b10818b0a0c06240e780c2011c07392311019039e0308121008e48c41428ba10512098c083805d01ce024410a82b081cf011c0309231174204840cd8b6f074e039c16242b180c2011c9188ba10e69066e06c851e82430314918804a818b423c918871480c3018409085c10cda066c06285dd0b4e4f0a0cdc12100c20ac42e0819b188e19b424c8b6f010a1a4a0cdc1210cda01848b982b10b82031c0cd8ae30bba2dbc2d4839d02861c7c57542b1808e170414182b10b8210dc297428380de1704336813702662304236826305161b74679852e849328140808a7c828700343d741218242018402381430492097c98982d70b2201c457191fb1ce9050e3378493028509260309173024226941e980468337031c1d385dc830b00d40198c1682872a7c549412180c2))) (q (q (ReplayFast.packedGroup 6 0x497c825f084e4d4c12b893925c607f20c7c9f7062e23ca06ac0a30c76193403b8415004e123c26b847921fe141406a89bf1016203c47989a101d2185c0c7895905de0b741298d9d244a482c37d817302ea178439786e112e6103413d83cf039e4d0a0c7c8f3137e03a40c788a9134216e424d892b1f1a1e843b6848102ae27e20c7c67111e60f0c3c482f904ca4aac3c9923123fa0c3443187c713ee06446668ceb02b632ec80e8c0081ab028c03b8027091e41ec282847901aa126c87f864d082a135c0c5874d0ea61d4439790250f46063c0ca85e10bbe178c315867506f207e46ce8953111206160748973030a115a0fcc87919ce234a0cacccf2751063e470912912990356282849b21fe18ec247847903161d3c3a887a30b4e14848ef913b26a63e3406a8379032a18ac4598869031e282a0cad3a904ae0b8c3c486f70ef6198a0c5c45b2226262a0c2c35d06f207b404c8313068608cc3868741154d035633888e113162444889826525561d3c331879310ae1d8c2a787c71c3d01de01389d501aa123c4ff80a308f214144d993230e9e1b4403b8969117202642de82eb015f07ac210823480ef447c02d867113aa27fc23c89b326461d3c3b6874d06f2126c50c838912820614000825f11724b8c213807701324ad40fe8a17035e02bc8324185928218a4370872f13aa183c4ff83f120f62404369861112e60adc128892108ae14341ae87d104fa0ca417089bb0e124b8c0f886c3256a0f1c0ca8a5a81ab009c24789ff014641ec23c863b13aa0fc420a84d721fe141448086d3093626cc30b83792646115c3a7874d0ea61d8c364872f204a25cc06a89410cc6197c2a7861914220c6c43792ab12d2222c9b788b881ab2754480861707e2094487680d512d2222c9dd41578b4e477a06ac67106ba1b4c480864d01aa11443a0870d02ae1fdc45c415786260d0a06ac05b022205cc15a925719a502be3288c668147009c24784d50a09023e2c485910ba5009e159802680cb18fc2e1818a804f009c2824017802e00741c1893a805f03542a94027804e0ebc847849708c2118c01782470bb645ac8b7402f898a19bc24d802f073e023c048801726c500be02d8693077207e40ab806524620c041488bc10dd21884152829b005e0f649368b27052209bc1bd82bf015230cc20587f3024a0d8432a916b03260f6a017d23124da2c9c0ab82e30772019413785b10cf21e843ce876d1ede00bc2ed80af0a9e0dbc19880170036028c0788af1152e30cc08881d308860ae424f86f112c61e3429d83570d8e08ac3f1818516a500be2c88b270b8e0dec15f802f06c602a4619840b032604941edcbdd24890a6e349829a87b3176c2ec8525235d0ebe0138497098a0f641d78247273e45ac2ed43af892e119423083af085e019607a80f7003601921ecc027077346b48d7866286b74bdc1238a2b273d042606c906b239e0422032c0650661009e01382b38a0a131c24b421f8bd2021a05fcc7318c60a5c6114027804e02fc282402f80b60dec39c84f11865009e24b802f09ae1414232846108c6009a05dc3db0275009e89d8027017610740fc869307b219720fcc3b907a6195465640bb875e0fcc8a088ef13762184171842f0dca48c471183c7043e1e8461983b916e20c3c0f286d10caa03fc11d90e31101009e33782b3004e07e46fa839f0176023c0488c35002601740848437253e262a0fcc05b2462388c07b80f502ae102c032806300ba044400d801900260c3c293894f03460d2404e83010caa240c57780a903f20a4439c8fc103ae37ea013c2b306b6009c0ab865d027627d417782f7110e0f6e32a8ba4804f0acc337802707b32e841804027a4621a4c0134185a462195461980a30cd20282013c40b1be63944187805b04de0dec18080a9030a2cc4293829117820a94013875d0392389c6b4815518c1055e918815686b7085c6fa42b3875e0fcc21782f92462388c07b80f5043e018c088801904da02a45788c33166206e4013835b1642102c1ec865511aa0f6c484872705661a8a217c6af073d0ebe02d911f0ff2097c8c9864b237a0eba1e9c96505be21aa172c25d055d07460e882e51e350ebe51f8178805f141401780bf898a125a017c3af22761414847852b017e198c2ae83d3005e10748478cd5060237ba1e9c42f13010ebe89d83af0a0a125c23284d725620f4a217ca1110de240434b89d487a710bc412852b0c9e198c1f991830ad619340d8830f0f2a01dc4dc847f0816149c0548b51022248c434886d5057e2cc43d5923d0e2207240e783db071a2eaa1d7c505092e11941d7402f8c7a0c240d8830f261211fc91880f5003200ba05fd131207614ac87b85fd0cc60f4c180805b061a26942e385cd017d10de57d8407166110be3c482f90cc6107c69143f3a0121aac02543d980ee1e546f98b31071a2e221d7c52b075d0f4e02d800124622a1c087806316250ebe9898a61232628fa113c227142d0d4614880ff087235821a6c96513da24f486a88b4864348c407b80f5243e0174009809d12910c7e18f931502ba0564613431fa19a395215fc37b15e1035606a8a5c854322dc17589668337066c646429b842e102a145c6c11ab22ca46a44279920e09e442740d582be059c06a8c4a8507057c6ac424984920a0c0af816718590a0e4e38dbc8493) (ReplayFast.packedGroup 6 0xb8c07c823684a310e40e34237847608dc12886eb111108de439910111910646429888912c2255c0d7819101fe358a10bca4b0795076e01385028127076c10b406185f6018431f89630c82188418182e3048e214c4b2888912ae079c0d785b701fe0d4436786e70ed60a74329853a80c30fcc17e8303012601820e3c30316de11fc0aac357051a071a049c5a1200603149d9802708722dba030c2fb12ca0c0c17d809312c642dc0aa823712b2195420593b300c1102e17d8889048e214c0f3823b05c6255c40f873b0da2438c4a64237898e01820aac37b111230cc09b936b12ae253407f8099183d024e17d888905f625940d782fd0a6a3e4c181823b05c60554049901d046e194c6e34155835e08ec20586550ca608dc71481551ae1102e7128c5f02aa359a1f9c2fb0fc20bf418182e30fba0954319882b0f8606bc2db81eb06a20f8e36683d99ede3f4a1d3c95910c60b6c479436389f6009a1a8c309061e0b8c67241b5807a41e2087c1b5021d0c861788ac8854f142c2848a008223009c28340db821e036c088416f974248c40b7428b94521d2a141c9650d1225a210bd0951009072e0f98cb2833712e425d89b083171b04141828a830f3e0c15741118b420a2205dc5a9031502d679a8f27080e34aa043c8a51106222454c88788107094c07492248093361c20b8e36804f021c247802709f201dc33684d7212e109c024801707d20f9c2e09003066209fc2f685fb08ee161c3ac85c11032033485b867307b248c4086810f01061a3c23f866100c6044400c8ba50f521eac05a85d503a61bbc36d856f057a0904499826f03f6061a024c02709f201dc0668427212e021c24790b70cda19cc95c8469161e10841f393b3069e0cc421c8aef09ae0c7c05d8b4f0226103c3468755033604b41f38a291372070c05a80488337111421f89d081770d8c1f94087804e01dc27c9097010e04dc4a49231092e0e9c025408789f22c3a041d265017501de01383e10106125c01384f907d20f9c03b82168107009c1f08087084e020c01384f907d2425c24b866f07a242040cd8ef707b617442e2830d04fe0be420584670395066e840897f13da26bc45a862d06ea1032043c083010e009c10b848f205e066a10bc027092e085c7c4419b93b613e449580ff054e066c1d38c8d2462354a153c0ff257210e41a88b8102823632041c08713fe020c01384f9054e19248e7836907d201de051807708410a9e04389ff084e009c14f821789f20f8c5184083810e27fc4ea89f107de109c10b8a19091e260401384f908f210ac153808326a22844192881b0ca63b9a153c9d512020c843698cdd1a7a29a4536815f1b06349c17c8968810719bc00092cd04ba11344378083171e2fd45d1846702b2057c0808b7d054e2f7a215c217053e28c49618439063d109e66b802688434c7400b40a387ea0f9c32491cf086a0d2c08280a2881b0bdc391440b881648c405d440ba12e0f6a1f9c1cf061d0f8e234830f0b92173c4f2830887b70c7c32a8c4880fb174409c8531026e01f42aa805a87b311dc84389488337066c9328d52810f009c1f08086879f385c32a8dea80b7016c8c543cb80b61ce21e3c05b0fd50ee602d8704810b016c04243af80b64d2a1b1c05b0891018602d8060818b016c062428d80b60a321abc05b179d0d3602d8e348687016c5f5432980b62db2108c05b04210c6e02d8ae285ff016c5e042b980b640e210cc05b04310ad602d85ac8567016c552421380b6084a0e2c05b03890a6e02d87d484ff016c2ee420580b6081213ec05b266109ee02d906084af016c215423580b60f8a119c05b0ff1082602d925483f3016c92f41cf80b647a20dac05b2335065602d919c831f016c7bc407980b601e20c5c05b1f3d061602d87d882a7016c2ce410180b6182206ac51b1359028e0da8a28810f115424b407784ca0be4324830d05560ab40828b1e804f021c06a8077004e141424784c913b626844ac849b014622a4495809903d609fa043c0d500ee009c24785050992276c8b385050992276c4d0849b05f60404815892b13f24eac2da833f010e06bc45441018dee099417f86430e3644e481582ab055a34540dd40d580ee009c24784790a0a03542b9936d0936062c3a990250d7e1d34814872f0e9e1b242648101081e0d3472190db02a61de424f83cb1506247a080c9af132e262c22c891081ab11e4282849b03161d4c81286bf0e9a40a43a786c9099243ec30a80d50146040486d81532096445a0a9c957120e459c17887e48203222465393bb110503564a68899171a127a057c885112e21ec0cb888e81470bf4184407780ee0354013848f014627ec311850509362684454935305ee452404c87a10f3e1b443b686e702a616442df89f9020202bc4ac4101915226844df810112564be417c901111e6487c85487c882a722a497b857b21a2218a080d15d020247cc0c78862814701dc06a80a3097611e40c587530ea240943d184bb26a6333c33c85e30c461ed2051c077097603540518415004e123c83d84790a0a062c3a887a3032a11e425d818b0ea61ad43a686e10e9e135c9a9818505c60bdc9c088b51132228443c88450c1e0de407482e108ae08240a94185a6a612ec0c587510f461d34397851b0cf217842ef862313a226bc47e88b506f206120cac05b0ce2)) (q (ReplayFast.packedGroup 6 0xdc497b42ff8c920bfa1d0d029106d0a2e69682a90c924992004c0090b7e0e8402f828a801316fc1f3800887b30be41e1911f06ae0f5e532824d060d07a612680048017002c0f441db8016076a088c00b0221050e005814286c7002c1b141cb8016072a051c00b014501de00580768517002c14540278016009a00bc00b002d083e005820e86db002c1b643bb80161a0a1d3c00b141d0e860058748871b002c6a241278016049a0ccc00b0331042e005810a856b002c15a43578016290a03dc00b00f5001600580048247002c09140fd801603f21a2c00b06890cf600587de8673002c4f343218016179a179c00b14610bb60058a2c85cb002c1ee4279801628a2121c00b14490566005925081f7002c510406d8016286a034c00b201d014e0058a0880a3002c121404f80161aea026c00b1381010600589b8807f002c4c9403d8016264200fc00b003d00ee0058068806335048c6400f82b23132006c5c102a5002e028800f25561f7401d87c303e20ce441e82f30c5e2d5c3f88a67048e4e7c0fd87b1009e013401f8031007a026426190fd0f421db4005882b071a14f48328fab18360cf42a781d501f626dc8df817f1889002e006800b074216fc7988235026a4c4a007c0510f8600fc01e800f0c664db48ee82fb071a1f7432083211011003e028800f05f229da007c83d0f860bdc03688330b76010400787dd00a607f440484230f3e40a49c887fa80a71f743dc87c300a620aa036c7b900a21f0c020803f0c4e18543c4882b107a1f74029d15d0fe1014602883a70f71014612380510f860104313882b0b6e1f841dd883d0c5620f43e187e1001a002c099827906020b943e582dd05da01b4380849b10121efc4084051807e0034005803b00a2014c3f088330f860e9c3dc8247026609e41dd830106ae20ac1eb87cb259a208c2b7855117de377a1ebc833107a188c16e825324161fc21ddc6330b824db44158c5b0fba153c8214279807e00ec01e8278874f1f0c00587e105be003401d813325a21fc2172c63d05c90e86020803f0ab215221c6c7c3105606bc3ee42e5807e00f417240bf81320bc405f4357808200fc2df844e8697130c25c89fe8647170412b42bfa1c20bac1ec871c85630e341eb42a799aa217a14ec0bd27150a366de8df9027a05046658b9324620ac213ccc2f1491094606c90ca820f04a42d0810704c60a2211bc53f230508c631d865f1eca34d2108c17f091e04d409b80df218906d677982731a79055e2778742828705f40bd8068827717442834007800e198a082c98112fa25ac446862b0bc902a60828e8280fb12ec0b440078276000c24b856b000e15742b68a4321fe44ec088807d259228a4054923100a904ee2b580070aba145c262834b25d6290c01340a99d06022e096852d0695001e2a78521000606d43e7849b10461fec40887670fcd000e11883e1000618ec00385050a0e123c26a40079486001c06186630ac60f84005808b25ee091c2c881431076030c00582108007001c1f080030222002c026913b0115000e00180070cc60f840ab903b018602a427d813b1fd20c8c2bd8247065104ee2b18fbf16362074094877e8153000c0da8a4280070f8409d848f0462135428280070742198c0bd80c3207615ac2b6856324a2000c3ed80a921ee39d4108cf311f2904ee2d383e10462140426a8399000e141c061866302f62c6a054c5c70421004631b80870d29001e33185630c9a0fb424782310152290c331856307da19341f0848f046202a427d8011028606d493c8007077630ec822906925ee0c0c41d82d5022710746fc40a987c20444282814307c200ec054803d02260e2426b84d520d2105409d42318c6e170434a80870af504ee09d874316cd01d603a8d39080e3d2a0f4ca43046d06466d28eef052e3aa2043c08704f20a740c88061060607a485b86630a9e174425e88ad2086280a0f4c08705fa19b433f84cb04a2021c265829d0c6e0644030830304760b8c32f860b0c3208c414681e911490a3631b84cb0cbe182c30c82310cc6174412a866b047618d407f828d138a22b415383ef03d6438c34d85ea851b139423282bf09de13d46ae42319316269c4cb89ab0a121cf20f4c1eb264a1de2043c29d00c2064412a83f305f60c0c11d82e303d20a3404381eb222e1bf436890e3134e262c31b865f004e182c118857f132d021e030828d05c60c0c17d82fd07e6064414e81e9114222b487d80270462021a146c8a900c207ac171819104aa08ec14689a08463132428141e989ae095411d824725a6126c11881e903d6445c37e86d121c60d5c23d898a86af095488b86ff0ea21bf43689021222615d47ec81ad035e39744e641e9927e21140f486b907e22282118c8a9048e43ec1d3823b04624f4c958899c853b0b8c17d82fd00c2064414e83519c8622d214ec23b04aa07ac88b86fd0da2438c4d7819713150a361f190e284a316841284279898e0fcc18181da8323018417e82fb05c6091c11d888303d6244487186cd1ede09e2030c2fd05f6241c03083f3060608dc87d8190846f009c10bccd70a0d06461238061208241c417d82fd2562258c7c9866d0cc615ac11b85a103223a0c8448217069506460c88873119e233446581af01fe10f46b84237849a01841f98663000a0c0c09680610cc6153c17d92b112c6) (ReplayFast.packedGroup 6 0x2472047c303011d012602480518bfa02d2024c30301921514029800923ee3ef4343804f02f602fc07b843122a201240288f7f17e20552028c3030012013c8fb8fbd00a610c48a88049016a09b42fa80c90a8a1a1c0bd80bf01ee0b3c0ad8497026a01bc0aa8051065e45b20adc3030012013c8fb8fbd00a610c48a8815b009307445b280491249056e24780c9060647c4046800900a610c48a8804f0a8a1a1c0bd80bf01ee091c0aac9bb10c205542608ef70aed02d618184ff009e023e04782d080a717cc30385fb00a6056a027c00902f6032418181e31232013c30385fb07f202d40adc2d308ce0ffa05ac1e3009e0c0c2fd8685019205ec48c815b09fe02fc07b80090169013e0f181430abe03240f1817b1232056c27f80bf01ee00241818437009e45441288fb105a602d615383ab067e3c0a027c43700123e4c06481e302f624640ad84ff017e03dc1818433009e2d940248929122a21f417b84210169013e00484370192078c0bd89190866192c05f8247083a078c0a18565048e03240bd815b09fe0c0c8fb83810ce2173430f8101087a125c02783b4887b19c4179803d059e0f2a21dc0bf075510de1818758885f012420743ab848e10721c0d29d17e10bbe17b802885430b4c13690ca84e30a9c0148ecd1e0a194c47e4109883a454c215402984e2291a004c3ab02f602fc07b8357001203241818109048e0104125929d24de454c85f801500260e04014841d03760aa47db82ab0c020f2c0e888fd1b7e330413a8de08013449c2c4830304ca0b4c8fb817b0496002421d9375055504261d5817b017e03dc0648303048e0104125936d085e0d8c0848e6b083a37e46f78df50cee1954150410986c609e407b8137165e123c20e843b086e04dc07b82a9055604242fa8919062a0bba217d36d049605ec0208247075602fc07b8303083a10ac597842f087741ac32392fe885f09e409b896d165e03dc21784378376157c8de82ee885f0aa415589a301b2181c26282ec85df0744177442b94e237da1d5c0bf0606077c1d582471751108e68b8ecd01d24d8447e43ab817e0c0c32486471f060aa48eb828b8032098e123844a842b2d6c53840bf860602fc3f987b717424dfc14540bf82f60c0c08380bf042a40748bd82850dba203414485fd0d0a0a9c0aac1550d52051c5f18b4d02c62dda10ac215060643ac05f8107054e453c0ce4259800219bc0ca820e842b0c0c05f875881e3419c47640bf820e024c0bd830306c609648758263229e03c426388ed173602fc58b40f1820e032415388ed084e052c0a68cc3171603c435382150755098e181825921d600041b1810702f6032421580f100260eac131809d03be050c217898d0846128c47682a7084e05345c5442f8c260d42215c30304b243ac41d82890bfa1a544c6425982f605c48bd883b101a04dc26384c5131a0a7c6d685e504b1109e1538dee884715a433142ef91fa1ac44da8a4710b60bbc42889430d2e257a210c677067f3bfc77e8d171df63be408f833f06261c3a20bd173082d106e32a900a882f2e5411c8225817a08948c8440b9d462cac6c982971dc10fc62fd81f887df19bc23885fb03290f8e11591eb18510f5e0618820848b030c12287d28757098c0bc4343a78a05e210fc1e10a5245e20c5d17f0fad060627f92ba82b7078c03441559e0636140b18c78827b3b8c0b18c7282331094326813d043e352401a815502364e2c25a8b8b014a032c05e8dd900422f646a1811906c2056c20a874503a6378a0adcaa1084a04f40aa818b09a604ac7d990fb0c6e0d0a0aac21f1a9204f4212864d198616ac8b98de31a86056c0aa8dff0302106c3a389230de60a5c5628dcb212a37020aac0c3154245cc0ce815b099a33843318793046e11d40aa8306843f04f47fe90d324624544094817f02b2087a09ec3ab246204f21d5cdb3134a45cc5c581411bdd087e05e83d6827b04f46f7418b8b42062c9c580bd033b381c61b81631a91056e10f819d07ae0f8c1f7815b17fa04fc61f89c50932101c1d58c3887df067465c89c5080e10146298499075636d21f1c21f07c60f5c0ce8cc3138a126420383ab1bf904f66d9813d19850f5e10f804a87ab0f5417a8b1487ab21fc17b8930843f10941eb821e867f1dd477c421f900e23b424983f5043e0cfc6f783d505d206c416943d58362476a19fc63b067e43dc5b9433f84663dfc68c42399bee2e440a38cc8843f10946288641115a1a748ee92d3093627149b6895b13e607ac1f886b9125d03fe11c80ff097e0cfc10f43c985e60d8c01f40fd846a03f21d0c4ff004d096e154906b055503ce44e809901e5038e5fb8f1c80c32fd46c48d3c800725342e0888901c62514001895b00c225647fd825712ae07944a985bd25a6126c31b869505c610f41f7825b0a9e15748d5896284b702642e0828107aa08ec1e890e30fd21b3c1d0896281c7222412d80e326da241a12dd2d32082132426583c881c7253404c904112c217044ab863501fe096c32c8959159a038a12dc957129a256c828895280c3410431b86950b8201844a6888908aa135c4a983c926923d7c12d874e879325344ac895b12c20f244a943f3a2f60a221f6c13104850f8e70290151b65086e3e9821a836b06d478c422383b20aa210ecfa71f06088a0f7c1ef04ce4cdc10e43dd98b6)))) (q (q (q (ReplayFast.packedGroup 6 0x40ec249837f072e0f2c33140858cda02120adc139057105562f983f0827b00f41f640eb823e03aa09dc36324f9041e2e08c5a8083010418341038156398a064c213063502de004809309320272054ccd70979027e52285631af10276004809301160662049c0270276198a045c0090612198c02492b10ad6174412390ff000e40ec004808b097a41bc69a8231138a3e1c1808093068a2f3468c8a52812742241e5408b849a198c2e680050b8e40ec0458103030a0124331879301161dfc2d0903b0b8e071a045c24d0cc60014958856b21fe0024216808a809309340248f6d0bea198c00280a90cae1e5a024c041226218f41ec903b0126027c02482af0bea09a481b85c70b9a0ae40e34049849a091c02091310126027c1ec80090496012404e81bb0b7e02dc09b8fa104ae126403f40b7849a01048988093013e092c00483d9009202740dd85bf2076071a04ec015165e02742698948813f03d433180191a46338a049d1311f0e0024126824700920f64898841d2076198c66b85c71c76134c02884ab14b9012603b82168083002418440318b4e0ec2004c303008206c400491db02520122004c3030082417c0498031001203249c5866302b6220c46282ef128101060498009060602dc04f824b00620024181808f011a45041328129134641ac155804120fe4dd204fc0310012027c74580bfa6da220a04fc24701260024181823b017e027c6ca8d4b0506094c0f382db05d60b0437e86d121c603c63cc89b2817f024c0048303016f011c3ac409f940a344c4ad82eb26d1024e00480c901264e2c5d040938062002406483030126023c34a85fd27160a22049c83b02560122047c5d7125d02368fb8400809f4444483404983d2198a018c03102560122018c303011a47dc1488fbd011a00c4027880d01260c0c148808f16ca027c6be8303001203242a280470279027e13988fd0caa02fc14b8d90812706c4027808d101a024c18182d1218a0b4c148808f00120a446878b65253a45d468c86630ba22d1427584e1016a119451d409386060a44047800904da0b448628d0f16ca198c68c85d1168a13bc3b7408f84a20a82046c08d009e0a44181808f012640ac7c98e8d035e0c0c815837b267226b2049c04f0606023c766808d0522024c7c98e8d035e091c4b1809f10762f5447d409f844e284a049c04f0606023c766829100124ac404980b70589024e12582470c8a10740008093050a291404f8529105902de14891510f4e33a2047c08d009e0a440048303047602dc04780f104aa0b0437e86d102aa041c0d690951f263f6401485bb11f24ac46ca41078192041a0aac291019240ac7c9810794ca2d92078c2910192234c01481df212a0a445b28e93025245440d7803b20fe258a05bc08d009e00c41488009060605540b48093020e0a2414280b7107617f40788d6b035e258c123809f0ab22fe20b4c27311a5055604681550755056e12385631809055612a804f00620a4400483030126041c142883b01e205546cb8d9114ea17446c7415582e2194c7e986ff0d7a364450284dd02d103c6139811d052e02fc50280f11d4e075c15e86ed09422afc24481471b9602d436e927d0a7103c67508a750ba22d1205fc6551d41023601880f1011a02fc1398878811b013c1488303011e21e40149095011a2d92078c04f06063b3465380bf80120c0c14485fd10761a54745404f86060024027880d05ea0bc445c86870c2a011a047c2910606041c0498b64809f0b9c1788888806300c4094804980123f82018c3030062056c148804901260c0c6868d0f0012349c32a804f03620b441d5404f808e281426e8d2a80930c0c0ad8291060601248fb8fbc80930c0c7c9902b054d00c66858d17052a32ba004c0c9060605c40bd80bf001203dc024836309fa013c8fb85451f7a00c4128808f01e2052c0aa815b8532056c67c82971961056e14a8293195505560a58b9b1106131c4a09295122103c618180c902f602fc0048049009e15141b191f71f7a13f4018825101ee02d44628883123e03a46948c13045e33f205acb2b0815023e1b180f716ca023c5cd84c7098a014c441894105ee345c01481490dba2f4a047c4a71e0100c616982d5067209b401890cb01e1014e45f88c710e222ec31685e4809f10ec02484fd06c605ec05f80f70012135c181804f1dfa3c047668d171dfe0d8468e84050caa114c3a386f3158a39e46f7909504a22d9415d8e9280a342fc194404f801201241b18303054e155c81584c706f645447c9813716ca2e6c474404986ae01240bd824b04f21402024c303009e0124028875902f602fc07b800906060eac1384051817e00240288053011b0a2c86540538606155c0ef8049009e02fc0bd80c90866395c1b3927506f62cbc0294051a29e01240288b2f00124544181875900a701240048303054e0672028c0bf04c50126028830300a6002427f804f0092023c13690cb086a17d48fb8fbd0d0e03242a2817b017e03dc0ad91f1091e0234123844b02aa0c5405a415b809201440278009060647dc02984ff011e09b48658435216217d434380bf02f6032424b9045266a056c7bf81f122da01bc108415b817e013c77b88fd00a20c0c029800909fe023c13690cb086a1a1c064854523ee05ec07b844b0702055451e40b583a22d9435885770846) (ReplayFast.packedGroup 6 0x6d409a88a3138a01d44874135836a06442778a0723962782044c66303c20b2c96f909f212a094483791d125c6069c2b48143092612744038f1d02ae06c44624019811207c400c82d70bfa4aac13690cb074e0bcc16a82fb092e0672044c1f100320b5c2fe92ab04da432c1d393130bea181c8c980e70b5e022415a92e5003e04d40d3832d06fa08dc900413583c204d200cc0e7018607c4930801903c24ca409ad1bf21a5006607380c303e2498499492ab00820bec84a92df101a04d400c812f034e06dc212817b05ca04220dbc25109ae201c24984d7011e0dcc0d8413581ce01bc994804125be203417d9173026a06dc0ddc17b05ca123c28041b7884a3a2c6ca8c6d01d220e407841b19b563abc14b8ef4833b41148338e1a82af34fc1398ef4828323d449682b713f903d65a48c07028e31c2073c1f126ed02d676c8d7b02c631c203fc5a7076900be28e829e801b19b40064011805e091c1258011001202d406285070b9e0f8496485c904f201fc07380ed01e901fe004807e81eb0c245ca81390309039e0048011016a0314017850707c2091c964921f172902d601780110012140c26c8424805f002400880b5048e039c07a901d02720504234802f2462055c56b83db140a0f4c25e8345039d055e0048011016a03d407381570eb24074008800902fe3a2a0abc011084900be07a814108d204e40048247002202d495e901d02ae0f2c073802f010e153451c8e8b0ca605fc502402f801200ba0bfc177278203c20abc5890b2205141a2802e828b2a3c0ad414181ce124a07ac009002202d41bd89492462002400880b506f6092414680e7048e11fc2268db709c21092073c009004d02d61b180c4816702cc3c8401382ae00fc54580b501ea039c00990c52182357c2fa85fd04fa051207ac0b500122e7205ac0b501ea00240d840f5816a00fc165812f1b1605045bf86dd02f203d205ac0e7033a32d401f8d8b028a357c05a817e836305146af419d807e4b7c1874157807e362c8b98b7f0283051c0a08cb525be357a073c03f0262362c18792df24de05fc65a40b59aee30a405581570046362c0fd80c32652360408e827303a602d4073924507520a447478d7281cf369c1b0835d1b460e946cd40b59aee434c05a83e31ae607748df40b59b1635dc61480ab03f6039c32a8da68027362c0fd8d77185202ac96f8cb51b2608b40d880c32652004c2d78d81023a09cc0e9823d0db21bbc7ce8291016a39340dc877d194d004e96f8cb521824c740ce8013021506c60bf8d8a833b362c28f817f828e2dfa0b4d2c11fad035684081690f42146c06a89ea82d31d8c3b687ad14162734306897c82af00d458e40d58dca03520a8c94112221794441412d84664be4325412199a20aba084c17b02fa00241c685da81a3317426a40bf8caa23f205bc4fd008d02c61748118814b46bc9a885da810b00440428357061d021604288ad010a4b2c00880a5016215742df897b050221e44588845114222341af8898814b010417180110b522b2c05240b187b244c496580030c9a21e444488b10f7a1f0445988b9108a16cc31584af199e082c33c40a58c7a029487b8878814b000c45c83d91112293445940a1814202ac94440a198d602c45a54085836218f4008830f2076020c1a683570082434c7fe83d92596000c32692b10f26021424c84930b4e0dfc050828709a610540528ce307d606dc74140a580820c3c24c914f0712434c7fe81290546208438383d7077602947f3841d015239ac6fa8d1d02ad02a674a8eb7045631ea050c66321a64c745979279037643645328ce2810b00441878357100e4ac486983d92596020c04291eb165e069c0dd8ce3204604a410d841c810b198c958863d00220c3c81d834d06ae434c7fe83d9010a172c065870719c63a2410e80a0810b00441878357256218f481d834d21a60f649658e75189e021402e812919c604847448831014310742154085a1a63ff40bf815923da3f9c0844083a2620044187804110aa0d5c001830100d7203412f812b05ae4aec73a40599d4a3afc1158c8880071854331855d26da417c171804906ae153c02c808300060214035884f00d6121c4974085915a121c422408380b20e2433180110b5245bc04282210fda184a035c2552086280c15f89ac80b31854001804906ae417c0b886372006126c17185c10c2a004402c806b0142169c1408acb0a9e43dc40390430ef21bfc35e8f8f171a261c04188dc814301ac02c86630a9e1574821897c80d701241ab905f02e218dc171936d21ee201c48f88c505ba020a02cc88d017e0954024835720be05c431b900309360b8c9b685c10c2a410400885a705021764565856d0ad64e3438390f7100e329c1618e870dfe1acc35e815102d60204058806b00b246c46b281cd249a470411f409d87f60c72045c3750cd607ac87085bd0ee50126187801180220124045809386020102045c049011605a40048093048e134c04e80a90956198c0f4812d087234646fc409d813a093404580090092024c26980a102d2091c0688ad7097a346204ed03b016e022c00480490126134c3bb809d0ba20e8c1cd83df2522073c1a781f503ee1b8c121849282d302dc04580090126134c04e8247033a38040b4419d8cc61e4c2b1856b043e0a1c19a8413263905a604e80090126)) (q (ReplayFast.packedGroup 6 0xac0f48c3f03da1d3c1e88c87026e4b8419d876d0bb60be40fe854f1282419450b4039800e0d8c24d93530072120c87281e90ea61d4481287a31f1a19e42f18623135e22d449e8099222e07d464340399316001c01c862313a100e61bc849b11421794206817107a20442010d2310086008402284c521650086034804306c6131401084fd007201548b989bf03162ff409f8150807330ac9618188804301a4021842d06c61314283800900fa020404d8c2b23d609445678c0f167e303414880210072301c32a812503a602ca04dcbfd22e60852040c4c500fa10144df407d80fa05240408b53185630f2040d17323d62e3a03eccc723d63042034c42d06c613140348e0d1e9234cc61580d90046047c25b90cb229613f414886a1192a3bac7a38009015a195465490771d8d01a61b184c5007201a403e80810a0e38447a88d37185609441ac8023023e00245f982911d92029c0ee865520ed0206262804306c613f404080551c2a33244df818b080e382a040c4fd06c61314615871480fb0d8c03e84fd010230fc615818881034b0c20b407d8a0e38448f58c9880d30f441b185070086011426484c500d205c44ff86230bca22a2034c043098a001c4fd4045898a2682021c42d06c6131426b804522e630ac03e804309fa04a406180090102385461f8e0d199238446ed8023023e026c0e181d500d23872040c04309fa01f42628045185645cc2168363082a135c70a8c3f1c1a38447058359015a0efc0e0404386c601148b9842d00fa1a842628c2b0102126c20a84d702220f446dd8e151c1a33240b9817506b2008c0c58e0b080e0c4c352832700860ddc2b8859f072901f626280f90992126c241820702e22c5c4ea807d05ee228203ec37900fa1adc35f8ff30f4a117c2f093a8840f1314088818f87c2419a022c3630e2a063c1b18415177e135c11c8483008a331c0a48b8e808b195402287470f0e1a420c7c429098a04dc128818f07b2081a110ce030909081e27e82018212187a0ffc201040e2ef40ff8bae840f081c1018e66840339e475a820117a5045e63e81631b1500d601a81171609087e4cc84aa843b0c1415e415b88e611bc1fe815a83c73cb40f18c83078a3ca210dc3a10bb1085e4ca8983128e065c48641c1862607020e3cbb717a23ba20bfd1c5098a071c0bf415182a22174723840519b108461a589a1097626ca105c5f11d6202fc75c4209898e0332102c29b004d07d617c896483d342a420b41d9801200620e3c60704ce037c176415190ba100c2048cdc804f010401384c503b2205c03b8300804f13141fa8fbb08ee0e8401380958b0e163c00485d880ef131417984c503b601dc09790cb03e901de0978a4100ee464440684c507ea076421a8621238610cc9368e57148201dc0bd817d00124ca40b8812f23220e8426b84150bb6153c1b58a510c4a24640e1893316ae47ac0a881c7137623bc26185e521fa245c3d088411086025443341c796422d3c05081c71aca3a1c5da894f0d3e1d1435290a5202e1c3432a8a53015208040f44151948205420e0c1c124d107d626292eb07ea3dac2198bfb0a01076612881da834b06943ad8bf883330dc4065803a830b29e45cc8e1509b638420bfc6490409016610d805882af49bc8a9801521ae082206dd2651742036a076c48b091225c2060c0cb271d019e0c181d91f0641240d240498092018c088832b00c6004473a825f05ae01240888671084a055c25e405f80ce017c044c39d0075018e12f828903ea097c04480630686085c8bd8338811303040958088818307d406386710182076c03b827900820c3c01f80ed0b92173c0c240c1a12e097c0fa8fff01824be406d80c70422134c0cc922b16ae004410584d3095605fc8c2421784be085a0fac1f50182031c40686ad0926066210bd0d3068507d606080c709aa097c1f381db101a05e4004814302f60784365917b05ad031e17d80408183030432091dc818308440fa821d01960fa41f280c1018e085c12f82d70442416c212821f22f60e7c5734221800209ec212821f89a2124426c421d84be07d416b821d06864b7c406421d842e097c0fa82d7224e416c108827900760da421992bb018907d610b825f000207c40fa821d0c720db40d28178843b097c2c88589042e1cfc18780cb007616442c4817903c2175210dcd7f18d208a46374217901a04ac109c011061d0846108880d02560122108c21101960122108c0050cc5082e56b8b0715ca080c43241f781b2268c094824483d70d843a284bf131d07a65b08407179249b41988bcb06220d020f3c3610f0649b45f241e387820ef464041dfa0aa22e20eeceed029234420ebc16702ca30a20e8cc3f02c635420e7cde70ca237b200dc01b2195071e72f8ca31da906760ce8eba837b2d545688c988377038c690814917b506de1e08033023e0ac20dac125023a34ea0d8cf3702c6321a0cecbbb029234020abc53708ca0b1c1dc413589fa4aea058c4ef0161022613c92ba80eb1ca473b82771dad014e6838cfd0456304a00cc04101ce07c400c81bd0186498433181e105964b7c84f879325564254128906f265245cc8e8808919c208d40dd846f0b622acc95c80530956138426e8da102c6325a029c66320de05c49589183026a014c0c88157138a01d446d415789de371467f8da8826b) (ReplayFast.packedGroup 6 0x12bc04c8c77182a09cc2f2862f11890016002821301de010401891eb010a011c0488b73194e01d444582fd171a02642568c77182a09cc02a40758122329c0188b7304260214023800523d603bc2578b8d013231dc60a827300e902460188085084a084c0208031010a011c002817101420a0c739809101e212bc8af40a19ffa4c7417e91bb04a20d2421740758062010404288f71b2a0bf4462887911a61be4470403788ca201c0224031806e037c109817d02f6002400291eb01de4c74597813706ae00c403a819c806300dc109817d001200145978137253a4ca4670857b07c206bc0b4803080eb388405081d300ea176c27e80ab027101d668e93471312135c1c6833302da187c4b880ad134649cc5778117037613f403a86550daa40ca01bc21301be05f40bd8009000a47ac26b80ef263a2cbc09b8465091e0e8499485a302120d5c2ed8d4d24f2082c01b8a510abe1dea01bc1cd0142262401b80e11ca203d468e9017214a263c04c882e81eb39444c48d0b1db23b5407a8bc7036e3b3a070ceb701522d7c414883e81bf084c0048005026e107406f848f07424ca42d140df883a16a41098005026e107400480df16ba16047d7815a81bf329c20e821302fa05ec0208171000a04dc99481f70a3e33842d791c301be03845c6846f279e13f4180888b0732179431086230c5a048433189ec827306ec08bc1170272058c5ba4139981205245a54091812222e2093c12703ae32840b08daa8157268c06c83f505d902464d98a0714e625a200bc00f02be059c60c4005842600240b28091002e001401981631bc2375c6a381d301563e1c0948cc10302008c08e8df3078213844c783611be900160b28c35000a024604881651bf100160048005002e05948b98225131237d47358dd709ba195409281d3140a23f427f8e750bb604246f99377017207ac6a68e4f0f65001605e809102ca198c2ae80050ad615b4094906f1bea37e46f08d47247e137420c8ce3039204e44914017a29e005a0c7d045079d054662791ec802f024400b81651bee02440a8818f0a010546048866f08e23eec23992ef0be617ec00b92270b0e166c2c791b3056614041e38123038229e206ecdf71bea1954242409183a205941b18091244e10aa048c17d00120d8c27e80dd0212313c2ed809124de4d5c018401b8cc6054493c801b1d05059620e821302ca03740e8c047010b0214001809281bb16a4008817b1f5e13f41b18007067a163c2e08fd70082034406e847506023e0c303889e82cb084c008841d171a07740bd833d0082329c8a7809903a219bc8f2816522de17cc30385fb07ea3e0c15982af126e0c020e8c1d1097231020eec01704250756268800709a905960b28e3c83a323cc16e89588397338471e41c583f64a740d1891682cb11c40e28b5c80fb09ac03e40ed81da25e2088c3570221003e0b2800e81470fdc05141558bfe05520d7c011237d06160088712813b0e0c04e405f80be06620accba1101a0c020a8d1ff0ab63efa089c70b0446374a00bc041002e3ff486987070226054421284e109ba383a0a8c113002e04a43c98ba702a212747e8810c82a3005c3c98ba7050e48c441d8ffd21a604a40ac870704620ecc0a8842b030a2dca089c0171ffa434c09481592462201c0898793050e038a089c0171ffa434c3838e13084a13bc70b40179ffa002402081cb050e124c24c85f30bfe181c2fd801707fa0bcc0ca82890cbe07440ea8877035e044a0eac2f321a63ff400485db2006075473a85bf0771075614485a7051e0c04157854103de044a0e8c1cb0ed20a1c2f980410bf6197c212849305e612a4256821f05fa085a0e5c807082e048a0d7c1cb17c1065e0d78868814f065c05341c99a8e0a5c6e441c3801234245e281471d79070684081b1930212344ea41ab85061be407841978f8a0e441c58b7a831730846b4822b1ae906260018041060205fe5ab91ad035505d64378a17128228444808e5b117105ce42488c510f2457447d415185f6464c8698009070e10ac01f89bb1a3212bc2688a7881fb08cc3c780fc827f16a4024806316ae4c4c00c85d906b64ca41b18fe88273050c0ed41278362364a091c1d11c35047e17a87ee81ff191c000866f03f100d60e4803481f324f450988b5135e02ce0d785b701fd02b60bf8026814f368c47f8d9a801f058c00740a3868e2b4a043c5c1010e176204dc25f1ffe048a040c08101363c942028d248137101c2018d2881030eb4799404d809a107c09382d907060e1403ec26d003d01d67898f17071e2f5a034cba100d2164489d80718256046c7f0937680d3067c5d0913b02564bdc0cc8c5a80ab234c47588fd032e2312022c07516d1010e73a8071072500e601392eb01461402015c1391559008620b895c800f132400382e3004200e445c82f5199e00ac4414039800e0b8c01084c905ee0bc4175894112d200ae32482650559001e0088007004213241b184c5093600ac02289ff13f622a42dc86230cf21e843b680390bb6313c2a780430b4e15ec1d885bf06de27e4832892b0c9204447e581090631010e008849b098a00ac02284c913fe22a400389fb0c4600e42ed854f0b7219e43d0876312ee044408489f70c1a26fa01cc3d107c210341ba8976805713241b184c5093600e44ea88b903be26cc008848321ca))) (q (q (ReplayFast.packedGroup 6 0x5ec00889a300f6176c9d184ff07ce09e4975846f069204f42fd92930366025c77b80f913d9025e0e0800b024d01ee0ed802302fa0d5c002807725364d1c0bd8011071a46c401d80a52306027409e807b031a449c9c6408b824e07047164089800a008c0ed820900f34b7c0ac4055826e008a028c04105fa031c00193b3008200ac2e0866d026e0014011800106c619f4087805509fa00449e4817d02f615ec2ed805100764e34038804f07a601e432a8de9029a2e1a038c0dd1bc1015609b850707d20f8413f8b94808b152c0e38970807715842af803a8057170401591b30bfa031c263804502f6008c1f98004808b00ac26381da8057031c015808b00e200ac001936d018e0044044846525be025c04d8543030a176c6a68285008a015204dc5c107ba49749e440978112031c2e085a7064601940a24071900e01c2045c0050002184c0624089808200ac9b684cb018e000c044866d002217042d385d9050203141f283d106460794171867d0116187c0238065032a024e8698a44811705c42128011093641241c6812b100e0014144824f012e22244b1840f120e02cc4a640898006004401584cb0b82010404485a5030a1754652856703320312044c011014a000c212936d018e0d441aa840f1c12024c04489710b3e272a044c0c7081e022404989711396262c284808a8127031c04480930a121174192873d1215024e1068a0c811325144b0832512a501c60158003018900ae2e08579174e00ac3ac400f801e01c2015d36b25a610942e0808901260c8496990030bfa00ac25e92c316c60c7a015d2df0055024e9698425200600442fd84d908de0dfc62780c1274502269b580cd087101e66e68de7052e353a02fc1d3043900ce62b8277180500ae144800480470104015800903ba008c17980050002083c12c83ef0bf60e846278e3c8047008c2fe802b03ba05f40498033000a0b5c2c4859100f217f400282d70b22162417c82fb001239d41f0821b244e419c0188df68067008c2fe802b001207740bd91a700660e8402f866307c209e49d1819f0112454c6f481cf044102260ee8033005605ec01185fd00be198c1f083a1051248c4044812309e21212044d0970067008c015800903ba00cc33d857b15e500d632a83d28067008c2fe802b051248c48d3826f001207740be817b1cea176c019839d0c4a02247f3833d08660d4c8228e891bba354c7098dd11bd60f3c05c8193006900ce01185fd00560a2491891a7001207740be817b01f639d42ed82d70c4a10cc0c7904507a637e2011c02b0126008c0009003032a0562011c1dd005600240bd800501ee0bec01980231c2e331c6f38df504e6413c4dd402380560024002803305f20bec04d81dd02f603dc1d084d7014637cc6fc8dd71bc2330405080b9024a19540e9802301f620d40f540a380560024002803305f20bec04d81dd02f603dc1d089bb015602846ee8dd5014632f2055ce13198a3794051c4bb04e623ca050d19301720d8473a85db05ae42b4725826d2196458c8178ccb1aa637446f5884d004600d204dc1dd0a020f8401581dd20ce385470d8de90caa0d5c801819b13fa130c4cf409383ba17bc2c2858d0bee19bc0088aa91536197c32a85d907c2086c2428aac8057076c0ee4017892a11f4015400f802e003c611815d1ab5017605e805d021a032c5ec8d430162017408680bd1a86032c5ec80c709de0f5408c407180e234ba03bc21300ee126c0ec4077802201dc95580c70126011c00c80e722e64e7c84a809b18aa38bc715822b1d15026e0bb8424812700cc063807703e20d8c00380930b523f9c26a846d061e02dc994835b0761024e06380858792075203bd31300ee04bc04d85fb0022031c95583170b5203f4031939f0bb6012409f8645033e3ff42b74077a62620345f68b5680e31eec648406984ba061c3f94065800a01a400885a91ffa434c0388065010a0a1414481a10c021e6c06485c1012501960388005002216a485e806921a606e47fe817100023f9c3c5858103ca16640f981a1075e01dc1e88707010a042c144931d049e17f4303809120061a54083849b05c615bc032833b014610944038097111225340b885bd01320f3439286bf02d5025e16486ff0d321af427b80f302d5024618082a71ade263203bc0110b4501c6008812b00e24aec2c892f480d301a43f940338032084a005c0911132001417d809100ee0044018800b0426006475e8ed918fe34848698e8b03a6025c326823f0db21bbc5628e810346062494e9192801700441098ebd1db231fc690800b03a60474019809700463c64852865506a60d9447e81431e42078451e40778142479c26184c10976224c03b88908143226c25f84ad0972229c45780271155024600282fb002200c404880a1042626cc25f8099095a12e46388c0901562f341ab8140815702ac07488f900ee23c2055c9bd004e2712050c00505f6004401889e318fe425404c8a3d11c5024600282fb002200c404882130142278c84a8a3d11c1028600284af098212ec05080ab01d230240b18cc104a232ba055c4c10156084403b8982815712bc4e240a191ae236401388da8123130c04c8c7e80630014109801902e226ec0188d1906ae23bc03a84c3013231dc04880bf1939024663b8273182900c6477803100eb21e417088448063) (ReplayFast.packedGroup 6 0x84c010811b00a2084c0958023001204d40038c4f01ae1352012c0c500450086012800f004616840178021025600249c592bb02a100860158020805f01449a381d48057008c2be802b0d39009601780ed005e003c2d0802100160094002402f804601445ca802d804e0752012c0830029007e0318014803337bc702814b1985005e0058212801f003c1098ba102564be40b7801902364aec00f81370046133c0aa82ff0b0a165c00b8493076d007e0078213174204ac07f9231003e18f4034401f8032003c97c80148033003c97c8213174204ac3f9825d02fa00641b184fd000e036c00f80ff1f060abc2fd802512da009a012c8c10395007e00792f90426006400384fd00122e8409587f304ba176c1ce810901a20692007c00f000900660008054802b109400d80150031007633780168037006c062802b026e0194020801f2716032c04385a7092a11f4038801d1bd1007e002801b018a0194869802b026e1704336828502ae39ac249869d0856007601a8e14803700ac02a4015a6da00544328065227500562128283002a0014011813703f60b7c011829b19d212a4008825d042605e48f58e8b00ce278a00ac42505060014008825d018a0a240bc817100ca039414e938b1d16019c43280cb08220b7c05486ff09d6053a009c01300560104269800b000a01e40ee40138026006c00a842521fe001200dc00b000a43fc01583f50cde002c00282ff0016006604781ab1d15004e1fa866f0016001417f8ffd03ba4c7412881148017004c2098015001603bc011400b802a008c02091eb001e004c20980150015004e00a801300ee0104008800f018e00640bd800100464b8412891eb253a45ec0ac81a9021200c41d0813880330064095801522f6008a00cc0150046010400790950026031c03b8865011e3a2c0ac803900320054008800f1f020bcc8cc825105c202d44f1818b052e058c6304019a1a64b840d14015802601dc00a929d0032104c02380b7005a0d8c4b6801e8033010400a82cb0026031c00c803b008d006602080150596004c03b8011018e13f408485db007646c200ac0c7010a004c008806b008d004e33180130046007400a8013007e118c1ab800f0ac612642d3801914ca006c86c4019818e003c0099193215a00648a792270aba158c2b681a7273e00946f08cc102ea00bc07482751aca247a017c17311c1009647789bb00ea02640b982e10066065c427401d86ae00ba00cc01500da004c1ab80c722b6134a00ac0c706ae1342009c3570082006400e8413001e005400880c7273e4a74338880701de47ac12890d303722c84166800b09a204ec01e80370026198c56f80570c9a016c00d866512da009200cc041003a104c07780c7043e00bc0088019253a01143318015059a19c4249803d00b647ac008802f00324a7400780c7043e434c00e8413002a07144278251037206445a380ef00c2328c3268031038602d44f18a3d00bd011640380e2805f031c2694025808a00945e18ebb028e341a012c2bd0de21b6c37684a1004a199c02f900d0482408c02989dd0406033c07581e6803b434c00a80410022031c96f8159034e068c30c80190cbe18ec2694015a5be003c00a818d21a64ac40df40158306005400e8041059a0b2c008867125c600bc93793290186338400c88270432198c09d927900b63fa2017d0d30082031c0ac817e80530d8c011400fa5f2003c0118059001e008c17c80c7000e0d8c02684d4801f00a417c802f001e434c04640399b2a23da007c02907864be4017804705f242a4007402f85f200bc95592f900520be415491fd04ca0ab432484d7078601240638009253a03bc0bd817d0072176c6278a5119a20d4c03f801f092e419c022808115be3ccc53f841a807302dc27f8001208a38b2014d2ab25f20be4132807b025203641ec89a304b647f4077929d00120124063912703fe00a48ba884b0072011c42384af147501ee91882f925560124185855280b30f64023404985c6010201dc0630022012473a82d725be05647dc4039898a0002017c011061900b602881d4804f007c1e4800109fa0424013800109fa044427d84c7000a00b45d0802e804f000427d84fd004e00b604a80d6804f000427d800525320cdc00084fb098e2e840ac82a70101007e00084fd022213ec26284c70cde4b7c235801102f605f408485db0c3e029401d801f000a2e84325810118160a9c040802e803f04c4000801109fa042405284c50bb605ec0be803b23060274097801f26522d5c263811108d604b48d8818d035a153c0b880270362035408282f7091a2282013c17d000213f400885db02f604c408480a5098a00ec8c1809d025e007c9948b57098e0444235812d2362063452883530cde187c03e81010c960a4415284fb25be01144d191eb15de2d3c56f802712e2029c01681610379009e27d81b509fa02047618d5502061cac32a8c9a8003076c01191eb00564b7c01382051346000427f83e119be018c01c8301054e022a000c027040a00040ed802323d605f40bd801106ae00ac33785010bb6119c01d812d23062cbc01c864b12ea040460582a703c6085c48980af0982016201cc1db0046009c10289a325be0224089402783b60d5c002807b004e00e413d83a1040101ee0ed817d00460d5c002807725364d1c8f5802b25be)) (q (ReplayFast.packedGroup 4 0xa000c003026e001c0008014800f000c003806f000611b484780151c06009a003c003263a001409980d30215000e0118003001a4c4c0048051000e003c1b18301054e0062006c009000e008c1b18b6f0012000c002835700ed0026004802b000600249898064801344ec001c009002e43c4007800d00060c02006c009002e43c4006800380a2000c00d400d801a008c00b801d06c6004c2d2801108c6075200ec00d0012005c8788007001e10ac00c811f009d004e003800d0096024c00b40118022001c0258023001243c40078013003e134c00e90ff02a616fc8a782610051007e01680228027008c00983631c05004e011800921e2134c87f8014801b008c004801721e2001c007821322a649bc2d38073001a007c02787ef05ea008400c83630026124a010c00f0601007e004821322a6169c9378073001a003c00b90f10602003c2134017802e0012004c0070b32164400f80210012012a010d13b003f007c003859b0b22009405d8020804b0094015c00b000900961ab90d3013d007e00880250046011c00f8e748053003c0484025804a00442c885891f5e008a012c0110b221624003802504362dba010c0051632164403283dd0285002618d8042800f001c0148213001e4e2c00580050012000c87f830100b900260058014800f) (ReplayFast.packedGroup 0 0x2130016084c002800110aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26919 : (runProg 6 (evenMask 217) (s26919,get4 s26919 0) p26919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h62 h64 h78 h79 h87 h92 h94 h96 h103 h106 h108 h120 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26919 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4604,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z5841 u62 62) u126 126),Z1088,Z1088⟩,⟨Z2145,Z6887,Z2145,Z2145⟩,⟨(R u121 Z2941 121),(R Z7364 u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z228,(R Z5219 u87 87),Z228,Z228⟩,⟨Z1314,Z6206,Z1314,Z1314⟩,⟨Z2353,Z7002,Z2353,Z2353⟩,⟨(R Z3258 u128 128),(R Z7528 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z517,(R (R Z5417 u62 62) u126 126),Z517,Z517⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6534 u94 94),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7108 u94 94),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3596,(R Z7737 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5707 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z6761,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),(R Z7244 u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4687 u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5966 u13 13),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,(R Z6907 u94 94),Z2212,Z2212⟩,⟨Z2999,(R Z7400 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1379,(R Z6260 u13 13),Z1379,Z1379⟩,⟨Z2404,Z7031,Z2404,Z2404⟩,⟨Z3352,(R Z7600 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z563 4),(R Z5472 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1720,Z6630,Z1720,Z1720⟩,⟨Z2585,(R Z7134 u94 94),Z2585,Z2585⟩,⟨Z3684,(R Z7766 u94 94),Z3684,Z3684⟩⟩,⟨⟨Z908,(R (R (R Z5730 u62 62) u103 103) u126 126),Z908,Z908⟩,⟨Z1959,Z6787,Z1959,Z1959⟩,⟨(R u53 Z2760 53),(R Z7278 u108 108),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5061 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6050,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2245,(R Z6929 u13 13),Z2245,Z2245⟩,⟨(R u121 Z3037 121),(R Z7451 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z367 68),Z5320,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1469,(R Z6330 u108 108),Z1469,Z1469⟩,⟨(R u15 Z2420 15),(R (R Z7058 u13 13) u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3489,(R Z7662 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z5508 u62 62) u126 126),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1787,(R Z6715 u13 13),Z1787,Z1787⟩,⟨Z2646,(R Z7173 u13 13),Z2646,Z2646⟩,⟨Z3725,Z7805,Z3725,Z3725⟩⟩,⟨⟨(R Z969 u87 87),(R Z5768 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1986,(R Z6824 u108 108),Z1986,Z1986⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7311 u13 13),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R (R (R Z4247 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5163 u62 62) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R Z6130 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2322,(R Z6961 u94 94),Z2322,Z2322⟩,⟨(R (R Z3102 u92 92) u108 108),Z7499,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u14 Z1517 14),Z6414,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u64 Z2462 64),Z7079,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3566,(R Z7701 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5575 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),(R Z6737 u92 92),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2699 120),Z7199,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3778⟩,⟨⟨(R u68 Z1012 68),(R (R Z5800 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u120 Z2070 120),Z6852,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2921 57),(R (R (R Z7343 u13 13) u92 92) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4416 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4616 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5854,Z1095,Z1095⟩,⟨Z2154,(R Z6891 u94 94),Z2154,Z2154⟩,⟨(R u121 Z2945 121),(R (R Z7372 u13 13) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z264,(R (R (R Z5233 u62 62) u87 87) u126 126),Z264,Z264⟩,⟨(R (R Z1337 u92 92) u94 94),Z6218,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u14 Z2361 14),Z7006,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3270 64),Z7575,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z541 u79 79),Z5451,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R Z6550 u94 94) u108 108),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7115,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3639,(R (R Z7743 u94 94) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5714 u103 103) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R (R Z6769 u13 13) u94 94),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R (R Z7252 u94 94) u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4702 u62 62) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,Z5982,Z1134,Z1134⟩,⟨Z2228,Z6913,Z2228,Z2228⟩,⟨(R u57 Z3003 57),(R Z7418 u108 108),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5290 u62 62) u87 87) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1388 u92 92),(R (R Z6276 u13 13) u108 108),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u15 Z2408 15),Z7038,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3359,Z7620,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z577 68),Z5480,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,Z6646,Z1735,Z1735⟩,⟨Z2602,Z7141,Z2602,Z2602⟩,⟨Z3692,Z7776,Z3692,Z3692⟩⟩,⟨⟨Z915,(R Z5737 u103 103),Z915,Z915⟩,⟨Z1966,Z6791,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7284 u108 108),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3889⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5086 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u120 Z1224 120),Z6078,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2254,(R Z6935 u92 92),Z2254,Z2254⟩,⟨(R u121 Z3041 121),Z7464,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z5329 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1473 u13 13),Z6350,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2433,(R Z7064 u13 13),Z2433,Z2433⟩,⟨Z3530,Z7674,Z3530,Z3530⟩⟩,⟨⟨(R u14 Z670 14),(R Z5535 u103 103),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1813 u103 103),(R Z6720 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,(R Z7179 u13 13),Z2662,Z2662⟩,⟨Z3733,(R Z7823 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z978 4),(R Z5776 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2000,(R Z6831 u92 92),Z2000,Z2000⟩,⟨(R u120 Z2895 120),(R (R Z7322 u13 13) u94 94),(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R (R Z4306 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5185 u62 62) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),(R Z6149 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z6968,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7507 u108 108),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5379 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1566,Z6434,Z1566,Z1566⟩,⟨Z2467,(R Z7085 u94 94),Z2467,Z2467⟩,⟨Z3577,(R Z7708 u92 92),Z3577,Z3577⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z5586 u62 62) u126 126),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u68 Z1851 68),Z6741,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2706,(R Z7217 u94 94),Z2706,Z2706⟩,Z3786⟩,⟨⟨(R u53 Z1032 53),Z5808,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u120 Z2076 120),Z6860,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2928 57),(R (R Z7349 u13 13) u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4644 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R (R Z5862 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2161,(R Z6896 u108 108),Z2161,Z2161⟩,⟨(R u57 Z2950 57),(R Z7384 u13 13),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z5259 u87 87) u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1341,(R Z6234 u13 13),Z1341,Z1341⟩,⟨(R (R Z2395 u106 106) u126 126),Z7013,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R Z7584 u92 92),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z546,(R (R (R Z5462 u62 62) u103 103) u126 126),Z546,Z546⟩,⟨Z1659,(R Z6581 u108 108),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7122 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3647,(R Z7751 u94 94),Z3647,Z3647⟩⟩,⟨⟨Z882,(R Z5719 u103 103),Z882,Z882⟩,⟨Z1942,(R Z6775 u13 13),Z1942,Z1942⟩,⟨(R u117 Z2745 117),(R Z7260 u108 108),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4723 u62 62) u126 126),Z88,Z88⟩,⟨Z1151,Z6002,Z1151,Z1151⟩,⟨(R Z2236 u108 108),(R Z6920 u13 13),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3013 57),(R (R Z7434 u92 92) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1392 u92 92),Z6294,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2412,Z7044,Z2412,Z2412⟩,⟨Z3425,(R (R Z7633 u92 92) u94 94),Z3425,Z3425⟩⟩,⟨⟨Z645,Z5493,Z645,Z645⟩,⟨(R Z1760 u106 106),(R Z6673 u108 108),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,Z7149,Z2610,Z2610⟩,⟨Z3712,Z7784,Z3712,Z3712⟩⟩,⟨⟨Z941,(R Z5751 u103 103),Z941,Z941⟩,⟨Z1971,Z6798,Z1971,Z1971⟩,⟨Z2806,(R (R Z7297 u13 13) u94 94),Z2806,Z2806⟩,(R (R Z3966 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5112,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),Z6094,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2267,(R Z6941 u108 108),Z2267,Z2267⟩,⟨(R u64 Z3069 64),Z7476,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z415 65),Z5337,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u94 94),Z6370,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7070,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3540,(R (R Z7690 u92 92) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R Z5544 u106 106),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R Z1817 u103 103),Z6725,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,(R Z7184 u13 13),Z2668,Z2668⟩,⟨Z3739,(R Z7833 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z6835 u92 92),Z2030,Z2030⟩,⟨(R u120 Z2904 120),(R Z7329 u13 13),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5193 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,Z6158,Z1299,Z1299⟩,⟨Z2344,(R (R Z6982 u92 92) u94 94),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7513 u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5389,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u15 Z1570 15),Z6478,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2472,(R Z7090 u108 108),Z2472,Z2472⟩,⟨Z3585,(R (R Z7723 u92 92) u108 108),Z3585,Z3585⟩⟩,⟨⟨Z758,(R (R (R Z5670 u62 62) u106 106) u126 126),Z758,Z758⟩,⟨(R u68 Z1863 68),(R Z6748 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z7222 u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3801⟩,⟨⟨(R u117 Z1058 117),(R (R Z5816 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2089 57),(R Z6869 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),(R (R Z7354 u13 13) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4548 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4668 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z5872 u62 62) u126 126),Z1121,Z1121⟩,⟨Z2196,Z6902,Z2196,Z2196⟩,⟨(R u121 Z2974 121),(R (R Z7390 u13 13) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1358,(R (R Z6250 u13 13) u92 92),Z1358,Z1358⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7023,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3337,(R Z7593 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),(R Z5467 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),Z6606,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z7129 u94 94),Z2576,Z2576⟩,⟨Z3677,(R (R Z7760 u94 94) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z895,(R Z5724 u103 103),Z895,Z895⟩,⟨Z1950,(R Z6783 u94 94),Z1950,Z1950⟩,⟨(R u117 Z2750 117),Z7266,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4729 u62 62) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,Z6018,Z1155,Z1155⟩,⟨(R Z2240 u108 108),(R Z6924 u13 13),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3027 121),(R Z7447 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),(R Z6310 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2416 15),(R Z7053 u13 13),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3463,(R (R Z7647 u94 94) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5500,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1764 u106 106),Z6690,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,Z7160,Z2634,Z2634⟩,⟨Z3719,Z7797,Z3719,Z3719⟩⟩,⟨⟨(R Z964 u87 87),(R Z5758 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1975,(R Z6808 u94 94),Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R (R Z7302 u13 13) u108 108),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5148 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1251 57),Z6114,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2318 u13 13),Z6947,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3076,Z7484,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z424 65),(R Z5365 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,Z6394,Z1499,Z1499⟩,⟨(R u64 Z2457 64),Z7074,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3547,(R (R Z7694 u92 92) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5564 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1827 4),Z6731,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2693 120),(R Z7192 u94 94),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3762⟩,⟨⟨(R u68 Z999 68),Z5793,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2055 u56 56),(R Z6844 u94 94),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z7334 u13 13),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5206 u62 62) u87 87) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,Z6178,Z1310,Z1310⟩,⟨Z2348,(R Z6992 u94 94),Z2348,Z2348⟩,⟨Z3237,(R Z7522 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z493,Z5402,Z493,Z493⟩,⟨(R u96 Z1580 96),(R Z6506 u92 92),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2482,Z7098,Z2482,Z2482⟩,⟨Z3591,(R Z7733 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5691 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u53 Z1885 53),Z6756,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z7235,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3808⟩,⟨⟨(R Z1070 u87 87),(R (R Z5830 u62 62) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2125 121),Z6879,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z7359 u13 13) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4582 u62 62) u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4612,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1090,(R (R Z5845 u62 62) u126 126),Z1090,Z1090⟩,⟨Z2147,Z6888,Z2147,Z2147⟩,⟨(R u121 Z2942 121),(R (R Z7365 u13 13) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z5220 u62 62) u87 87) u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1322,(R Z6213 u108 108),Z1322,Z1322⟩,⟨(R u14 Z2355 14),Z7003,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3259 u128 128),Z7535,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z523,Z5424,Z523,Z523⟩,⟨(R u96 Z1640 96),(R Z6536 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7112,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3613,(R Z7738 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5708 u103 103) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z6764 u13 13),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),(R Z7245 u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4688 u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1127 u94 94),Z5970,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2214,Z6908,Z2214,Z2214⟩,⟨(R u57 Z3000 57),(R Z7401 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z5282 u87 87),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1384,(R Z6262 u13 13),Z1384,Z1384⟩,⟨(R u15 Z2405 15),Z7032,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z564 4),Z5474,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1726,(R Z6634 u108 108),Z1726,Z1726⟩,⟨Z2597,(R Z7135 u94 94),Z2597,Z2597⟩,⟨Z3686,(R Z7771 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z911,(R Z5731 u103 103),Z911,Z911⟩,⟨Z1961,(R Z6788 u108 108),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z7279,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5063 u87 87) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1219 96),Z6054,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2248,(R Z6930 u13 13),Z2248,Z2248⟩,⟨(R u121 Z3038 121),Z7457,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z371 68),Z5324,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1470 u13 13),Z6334,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u15 Z2421 15),(R Z7059 u13 13),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩,⟨⟨(R u14 Z667 14),Z5529,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1789,Z6716,Z1789,Z1789⟩,⟨Z2649,(R Z7176 u13 13),Z2649,Z2649⟩,⟨Z3727,(R Z7808 u108 108),Z3727,Z3727⟩⟩,⟨⟨Z970,(R Z5769 u106 106),Z970,Z970⟩,⟨Z1990,Z6825,Z1990,Z1990⟩,⟨(R u117 Z2843 117),(R Z7316 u13 13),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R (R Z4248 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5170 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),Z6134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2323,Z6962,Z2323,Z2323⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z7501 u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z436,(R Z5372 u103 103),Z436,Z436⟩,⟨Z1553,Z6418,Z1553,Z1553⟩,⟨Z2463,Z7080,Z2463,Z2463⟩,⟨Z3569,(R Z7702 u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5579 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1837 4),(R Z6738 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2703 120),Z7202,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3780⟩,⟨⟨(R u68 Z1015 68),Z5801,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2071,Z6853,Z2071,Z2071⟩,⟨(R u57 Z2922 57),(R (R Z7344 u13 13) u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4505 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4641 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R (R Z5855 u62 62) u126 126),Z1098,Z1098⟩,⟨Z2157,Z6892,Z2157,Z2157⟩,⟨Z2946,(R Z7373 u13 13),Z2946,Z2946⟩⟩,⟨⟨(R Z275 u78 78),(R Z5234 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1338 u92 92),Z6220,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u14 Z2363 14),Z7009,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R (R Z7578 u92 92) u94 94),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z543,(R (R Z5452 u62 62) u126 126),Z543,Z543⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6554 u94 94),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7118 u92 92) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3641,(R Z7744 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1935,(R Z6770 u13 13),Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R Z7253 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4704 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5986 u92 92),Z1135,Z1135⟩,⟨Z2232,Z6914,Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z7420,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5291 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1389 u92 92),(R Z6278 u13 13),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2409,Z7040,Z2409,Z2409⟩,⟨Z3373,(R Z7623 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5486 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1736,(R Z6654 u108 108),Z1736,Z1736⟩,⟨Z2607,Z7142,Z2607,Z2607⟩,⟨Z3696,(R Z7777 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z916,(R (R (R Z5741 u62 62) u103 103) u126 126),Z916,Z916⟩,⟨Z1968,Z6793,Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z7287,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3890⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5087,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z6082 u108 108),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2263,(R Z6936 u94 94),Z2263,Z2263⟩,⟨Z3050,Z7470,Z3050,Z3050⟩⟩,⟨⟨(R u68 Z378 68),(R Z5330 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1485,Z6351,Z1485,Z1485⟩,⟨Z2439,(R Z7065 u13 13),Z2439,Z2439⟩,⟨Z3531,(R Z7678 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z671 14),(R Z5539 u103 103),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1814 u103 103),(R Z6721 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2663,(R Z7180 u13 13),Z2663,Z2663⟩,⟨Z3735,(R Z7824 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2001,(R Z6832 u92 92),Z2001,Z2001⟩,⟨(R u120 Z2897 120),(R Z7323 u13 13),(R u120 Z2897 120),(R u120 Z2897 120)⟩,(R (R Z4308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5190 u62 62) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z6150 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z6972 u94 94),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7508,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z464,(R (R (R Z5380 u62 62) u106 106) u126 126),Z464,Z464⟩,⟨(R u15 Z1567 15),Z6442,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u64 Z2468 64),Z7086,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3579,(R Z7714 u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R u68 Z1854 68),Z6744,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2709 120),Z7218,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3787⟩,⟨⟨(R u53 Z1038 53),(R (R Z5809 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2078 u103 103),Z6863,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7350 u13 13) u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4545 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5866 u62 62) u126 126),Z1108,Z1108⟩,⟨Z2162,Z6897,Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R Z7385 u13 13),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z281,(R (R Z5260 u87 87) u103 103),Z281,Z281⟩,⟨Z1346,(R Z6236 u13 13),Z1346,Z1346⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z7017 u108 108),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3317,(R Z7588 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z548 4),(R Z5463 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),(R Z6582 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7123 u92 92) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3671,(R (R Z7754 u94 94) u108 108),Z3671,Z3671⟩⟩,⟨⟨Z885,(R Z5720 u103 103),Z885,Z885⟩,⟨Z1945,(R Z6776 u13 13),Z1945,Z1945⟩,⟨(R u117 Z2747 117),Z7261,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4724 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,Z6006,Z1152,Z1152⟩,⟨(R Z2237 u108 108),(R (R Z6921 u13 13) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3014 57),(R (R Z7439 u92 92) u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5305 u62 62) u87 87) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1396,Z6298,Z1396,Z1396⟩,⟨Z2413,(R Z7048 u108 108),Z2413,Z2413⟩,⟨Z3456,(R Z7639 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5494,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1761,(R Z6674 u108 108),Z1761,Z1761⟩,⟨Z2611,Z7154,Z2611,Z2611⟩,⟨Z3713,(R Z7787 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z945,(R (R (R Z5752 u62 62) u103 103) u126 126),Z945,Z945⟩,⟨Z1972,Z6800,Z1972,Z1972⟩,⟨(R u53 Z2817 53),(R Z7298 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4179⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5113 u62 62) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z6102,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2268,Z6942,Z2268,Z2268⟩,⟨(R u64 Z3070 64),(R Z7479 u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5338 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),Z6374,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7071 u92 92),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3542,(R (R Z7691 u92 92) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨Z1818,(R Z6726 u108 108),Z1818,Z1818⟩,⟨Z2670,(R Z7185 u13 13),Z2670,Z2670⟩,⟨Z3741,(R Z7834 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z987 4),(R Z5787 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2032,(R Z6839 u94 94),Z2032,Z2032⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7330 u13 13),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5194 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,Z6162,Z1300,Z1300⟩,⟨Z2345,(R Z6983 u92 92),Z2345,Z2345⟩,⟨Z3211,(R Z7516 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5395 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1571,(R (R Z6494 u92 92) u94 94),Z1571,Z1571⟩,⟨(R u64 Z2473 64),Z7091,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3586,(R (R Z7724 u92 92) u108 108),Z3586,Z3586⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5677,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7223,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3803⟩,⟨⟨(R u117 Z1059 117),(R (R Z5821 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),Z6870,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R (R Z7356 u13 13) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4554 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z5954,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,Z6904,Z2198,Z2198⟩,⟨(R u121 Z2976 121),(R Z7392 u13 13),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5267 u87 87) u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1363,(R (R Z6252 u13 13) u92 92),Z1363,Z1363⟩,⟨Z2401,(R Z7027 u108 108),Z2401,Z2401⟩,⟨Z3339,(R Z7594 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z557 4),(R Z5468 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R Z6610 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R Z7131 u94 94),Z2581,Z2581⟩,⟨Z3680,(R (R Z7761 u94 94) u108 108),Z3680,Z3680⟩⟩,⟨⟨Z897,(R Z5725 u103 103),Z897,Z897⟩,⟨Z1952,Z6784,Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z7268,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4730 u62 62) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,Z6022,Z1182,Z1182⟩,⟨Z2241,(R Z6926 u13 13),Z2241,Z2241⟩,⟨(R u121 Z3028 121),(R (R Z7448 u94 94) u108 108),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5316 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),Z6318,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2417 15),(R Z7054 u13 13),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3464,(R Z7648 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5501 u62 62) u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1765,Z6694,Z1765,Z1765⟩,⟨Z2635,(R Z7163 u108 108),Z2635,Z2635⟩,⟨Z3721,Z7799,Z3721,Z3721⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1976,(R Z6819 u94 94),Z1976,Z1976⟩,⟨(R u53 Z2821 53),(R Z7303 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5154 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1254 57),Z6117,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2319 u13 13),(R Z6949 u94 94),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7491 u94 94),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5366 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1505,Z6402,Z1505,Z1505⟩,⟨Z2459,Z7075,Z2459,Z2459⟩,⟨Z3548,(R (R Z7695 u92 92) u94 94),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5570 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1831 4),(R Z6732 u13 13),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z7193,Z2694,Z2694⟩,Z3763⟩,⟨⟨(R u68 Z1002 68),(R (R Z5794 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2056 u56 56),(R Z6845 u94 94),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z7339 u13 13),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩,(R (R Z4363 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5211 u87 87) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,Z6182,Z1311,Z1311⟩,⟨Z2349,(R Z6995 u94 94),Z2349,Z2349⟩,⟨Z3255,(R Z7525 u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z5410 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1583 96),(R (R Z6514 u92 92) u108 108),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,(R Z7102 u108 108),Z2484,Z2484⟩,⟨Z3593,(R Z7734 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5696 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1891 53),Z6758,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R (R Z7238 u92 92) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3809⟩,⟨⟨Z1076,(R (R Z5835 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6884,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),(R (R Z7360 u13 13) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R (R Z4584 u62 62) u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4613 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R Z5850 u62 62) u126 126),Z1091,Z1091⟩,⟨Z2149,Z6889,Z2149,Z2149⟩,⟨(R u121 Z2943 121),(R Z7366 u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z251,(R (R Z5224 u87 87) u103 103),Z251,Z251⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6214 u108 108),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u14 Z2357 14),(R Z7004 u108 108),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3260 u128 128),(R Z7541 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z529,Z5428,Z529,Z529⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z6538 u94 94),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7113 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3620,(R Z7739 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5710 u103 103) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),(R Z6767 u13 13),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R Z7248 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4690,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1128 u94 94),Z5974,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2215,Z6910,Z2215,Z2215⟩,⟨(R u57 Z3001 57),(R Z7412 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R (R (R Z5283 u62 62) u87 87) u126 126),Z334,Z334⟩,⟨Z1385,(R Z6270 u13 13),Z1385,Z1385⟩,⟨Z2406,Z7034,Z2406,Z2406⟩,⟨Z3355,Z7602,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z566 4),Z5478,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1729,Z6638,Z1729,Z1729⟩,⟨Z2598,Z7137,Z2598,Z2598⟩,⟨Z3688,Z7772,Z3688,Z3688⟩⟩,⟨⟨Z913,(R Z5733 u103 103),Z913,Z913⟩,⟨Z1963,Z6789,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7280,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5071 u62 62) u87 87) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1222 96),Z6070,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2250,Z6933,Z2250,Z2250⟩,⟨(R u121 Z3039 121),Z7458,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5325 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1471 u13 13),Z6338,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2428,(R Z7062 u13 13),Z2428,Z2428⟩,⟨Z3498,Z7664,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z5530 u62 62) u126 126),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1799,Z6717,Z1799,Z1799⟩,⟨Z2660,(R (R Z7177 u13 13) u92 92),Z2660,Z2660⟩,⟨Z3729,Z7813,Z3729,Z3729⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1995,Z6826,Z1995,Z1995⟩,⟨(R u120 Z2891 120),(R Z7317 u13 13),(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z4254⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5176 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),Z6138,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2325,Z6964,Z2325,Z2325⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z7502 u94 94),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z440,(R Z5373 u106 106),Z440,Z440⟩,⟨Z1564,Z6422,Z1564,Z1564⟩,⟨(R u64 Z2464 64),Z7082,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3574,(R Z7706 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5584 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1838 4),Z6739,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2704 120),(R Z7205 u94 94),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3782⟩,⟨⟨Z1023,Z5804,Z1023,Z1023⟩,⟨(R u120 Z2072 120),Z6857,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2924 57),(R (R Z7347 u13 13) u92 92),(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4642 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,(R (R Z5860 u62 62) u126 126),Z1100,Z1100⟩,⟨Z2159,Z6894,Z2159,Z2159⟩,⟨(R u57 Z2948 57),(R Z7379 u13 13),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5256 u62 62) u87 87) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1339 u94 94),Z6222,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u14 Z2366 14),Z7010,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R Z7579 u92 92),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5455 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z6558 u94 94),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7119 u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3642,(R Z7745 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z859,(R (R Z5716 u103 103) u106 106),Z859,Z859⟩,⟨Z1937,(R Z6773 u13 13),Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R Z7254 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4721 u62 62) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z5990 u94 94),Z1137,Z1137⟩,⟨Z2233,(R Z6917 u13 13),Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7428,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1390 u92 92),(R Z6280 u13 13),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u15 Z2410 15),(R Z7042 u92 92),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3413,(R Z7624 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5487,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1744,Z6658,Z1744,Z1744⟩,⟨Z2608,Z7143,Z2608,Z2608⟩,⟨Z3707,Z7779,Z3707,Z3707⟩⟩,⟨⟨Z917,(R (R (R Z5745 u62 62) u103 103) u126 126),Z917,Z917⟩,⟨Z1969,(R Z6796 u94 94),Z1969,Z1969⟩,⟨(R u117 Z2786 117),(R Z7295 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3891⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5088,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6086,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2264,Z6937,Z2264,Z2264⟩,⟨Z3052,(R Z7474 u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z379 68),Z5331,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1487,(R Z6358 u92 92),Z1487,Z1487⟩,⟨(R (R Z2449 u79 79) u103 103),Z7068,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3538,(R (R Z7688 u92 92) u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u14 Z672 14),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1815,Z6722,Z1815,Z1815⟩,⟨Z2665,(R Z7182 u13 13),Z2665,Z2665⟩,⟨Z3737,(R Z7825 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2002,(R Z6833 u92 92),Z2002,Z2002⟩,⟨(R u120 Z2898 120),(R (R Z7327 u13 13) u108 108),(R u120 Z2898 120),(R u120 Z2898 120)⟩,(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5191,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R Z6151 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6978,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7509,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z469,Z5387,Z469,Z469⟩,⟨Z1568,(R Z6450 u92 92),Z1568,Z1568⟩,⟨(R u64 Z2470 64),Z7087,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3582,(R Z7719 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z730 15),(R Z5666 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1857 68),Z6745,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2710 120),Z7220,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3789⟩,⟨⟨(R u53 Z1041 53),(R (R Z5814 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2083,(R Z6864 u108 108),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R (R Z7351 u13 13) u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4546 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5867,Z1114,Z1114⟩,⟨Z2189,Z6898,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z7388 u13 13) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z5261 u87 87) u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1347,(R Z6242 u13 13),Z1347,Z1347⟩,⟨(R (R Z2398 u78 78) u126 126),Z7018,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3331,(R Z7591 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),(R Z5464 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),Z6585,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7124 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3674,(R Z7755 u94 94),Z3674,Z3674⟩⟩,⟨⟨Z887,(R Z5722 u103 103),Z887,Z887⟩,⟨Z1948,Z6781,Z1948,Z1948⟩,⟨(R u117 Z2748 117),Z7262,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4727,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,(R Z6010 u108 108),Z1153,Z1153⟩,⟨(R Z2238 u108 108),(R (R Z6922 u13 13) u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3015 57),(R Z7441 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5310 u62 62) u87 87) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1397,Z6302,Z1397,Z1397⟩,⟨(R u15 Z2414 15),Z7049,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3458,(R Z7643 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5496,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),(R Z6678 u108 108),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z7155,Z2613,Z2613⟩,⟨Z3716,(R Z7788 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z952,(R Z5755 u106 106),Z952,Z952⟩,⟨Z1973,(R Z6801 u108 108),Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R Z7299 u13 13),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5136 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),(R Z6106 u13 13),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6943,Z2295,Z2295⟩,⟨(R u64 Z3071 64),(R Z7480 u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z421 65),Z5360,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u94 94),(R Z6382 u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7072 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3543,(R (R (R Z7692 u92 92) u94 94) u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z710 15),Z5556,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),Z6727,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z7190,Z2680,Z2680⟩,⟨Z3756,(R Z7843 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2035,(R Z6842 u94 94),Z2035,Z2035⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7332 u13 13) u92 92),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5198 u87 87) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,(R Z6170 u13 13),Z1302,Z1302⟩,⟨Z2346,(R Z6988 u92 92),Z2346,Z2346⟩,⟨(R u64 Z3218 64),(R (R Z7517 u92 92) u108 108),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5396,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u15 Z1572 15),(R Z6498 u92 92),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2474 64),(R Z7096 u92 92),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3587,(R Z7727 u92 92),Z3587,Z3587⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5678 u62 62) u126 126),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u53 Z1874 53),(R Z6754 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),(R Z7228 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3805⟩,⟨⟨(R u117 Z1067 117),Z5822,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),(R Z6875 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R (R (R Z7357 u13 13) u94 94) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4685 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),Z5958,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,Z6905,Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7393 u13 13),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5268 u87 87) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1366,(R (R Z6254 u13 13) u94 94),Z1366,Z1366⟩,⟨Z2402,(R Z7028 u108 108),Z2402,Z2402⟩,⟨Z3341,(R Z7595 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z560 4),(R Z5470 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1706,Z6614,Z1706,Z1706⟩,⟨Z2582,(R (R Z7132 u94 94) u108 108),Z2582,Z2582⟩,⟨Z3682,(R Z7763 u94 94),Z3682,Z3682⟩⟩,⟨⟨Z899,(R Z5727 u103 103),Z899,Z899⟩,⟨Z1954,Z6785,Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R Z7273 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4732 u62 62) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1203 u32 32),Z6042,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,(R (R Z6927 u13 13) u108 108),Z2243,Z2243⟩,⟨(R u121 Z3029 121),(R Z7449 u94 94),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z5317 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),Z6322,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,(R Z7056 u13 13),Z2418,Z2418⟩,⟨Z3465,(R Z7649 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5506 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1771,Z6702,Z1771,Z1771⟩,⟨Z2639,(R Z7164 u108 108),Z2639,Z2639⟩,⟨Z3722,Z7800,Z3722,Z3722⟩⟩,⟨⟨Z967,(R Z5760 u106 106),Z967,Z967⟩,⟨Z1982,Z6820,Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R Z7304 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R (R Z4245 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1265 121),Z6118,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2320 u13 13),Z6959,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7493,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5368 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u14 Z1506 14),(R Z6406 u92 92),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u64 Z2460 64),(R Z7077 u108 108),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3550,(R Z7699 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z714 15),Z5571,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1833 4),Z6733,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2697 120),(R Z7197 u108 108),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3775⟩,⟨⟨(R u68 Z1006 68),Z5795,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2067,(R Z6846 u94 94),Z2067,Z2067⟩,⟨(R (R u120 Z2911 120) u128 128),(R Z7340 u13 13),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5213 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1312,(R Z6190 u92 92),Z1312,Z1312⟩,⟨Z2350,(R Z6997 u94 94),Z2350,Z2350⟩,⟨Z3256,(R (R Z7526 u94 94) u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z5415 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1586 96),(R Z6518 u92 92),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2489,Z7103,Z2489,Z2489⟩,⟨Z3594,(R Z7735 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5700 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1903 117),(R Z6759 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),(R Z7239 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩,⟨⟨Z1082,Z5836,Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6885 u13 13),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R Z7362 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4614 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R (R Z5852 u62 62) u126 126),Z1093,Z1093⟩,⟨Z2151,(R Z6890 u92 92),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z7367 u13 13),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z258,(R Z5232 u87 87),Z258,Z258⟩,⟨(R (R Z1336 u92 92) u94 94),Z6217,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2359,Z7005,Z2359,Z2359⟩,⟨(R Z3261 u128 128),(R Z7568 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5429 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z6539 u94 94),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7114,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3637,(R Z7742 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5712 u103 103) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u103 103),(R (R Z6768 u13 13) u92 92),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2740 117),(R Z7250 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4701 u62 62) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1131,Z5978,Z1131,Z1131⟩,⟨Z2226,(R Z6912 u108 108),Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R Z7413 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5284 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1386,(R (R Z6273 u13 13) u108 108),Z1386,Z1386⟩,⟨Z2407,(R Z7037 u13 13),Z2407,Z2407⟩,⟨Z3357,Z7603,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5479 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1734,Z6642,Z1734,Z1734⟩,⟨Z2601,(R Z7140 u108 108),Z2601,Z2601⟩,⟨Z3691,Z7773,Z3691,Z3691⟩⟩,⟨⟨Z914,(R (R (R Z5736 u62 62) u103 103) u126 126),Z914,Z914⟩,⟨Z1965,Z6790,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7283 u108 108),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3888⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5081,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6074,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2253,Z6934,Z2253,Z2253⟩,⟨(R u121 Z3040 121),(R Z7463 u108 108),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z373 68),Z5326,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1472 u13 13),Z6342,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2430,(R (R Z7063 u13 13) u108 108),Z2430,Z2430⟩,⟨Z3505,Z7669,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z669 14),(R Z5533 u103 103),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1805,Z6719,Z1805,Z1805⟩,⟨Z2661,(R (R Z7178 u13 13) u94 94),Z2661,Z2661⟩,⟨Z3730,Z7819,Z3730,Z3730⟩⟩,⟨⟨(R u4 Z976 4),(R Z5773 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1998,(R (R Z6829 u92 92) u94 94),Z1998,Z1998⟩,⟨(R u120 Z2892 120),(R (R Z7321 u13 13) u92 92),(R u120 Z2892 120),(R u120 Z2892 120)⟩,(R (R Z4305 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5181 u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),Z6142,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2328,(R Z6966 u108 108),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7503,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z5375 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u15 Z1565 15),(R Z6430 u108 108),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2466 64),Z7083,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3575,(R (R Z7707 u92 92) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z725 15),Z5585,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1848 68),Z6740,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2705 120),(R Z7216 u92 92),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3784⟩,⟨⟨(R u53 Z1027 53),(R (R Z5805 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2073 120),(R Z6858 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2927 57),(R (R (R Z7348 u13 13) u92 92) u108 108),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4643 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5861,Z1101,Z1101⟩,⟨Z2160,Z6895,Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R Z7383 u13 13) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5258 u87 87) u103 103) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6226,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2376,Z7012,Z2376,Z2376⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7582 u92 92),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z5457 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z6570,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7120 u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3645,(R (R Z7749 u94 94) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z5718 u103 103),Z864,Z864⟩,⟨Z1939,(R (R Z6774 u13 13) u108 108),Z1939,Z1939⟩,⟨(R u117 Z2744 117),Z7259,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4722 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z5998,Z1146,Z1146⟩,⟨Z2234,(R Z6919 u13 13),Z2234,Z2234⟩,⟨(R u57 Z3012 57),Z7431,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5297 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1391 u92 92),(R Z6286 u13 13),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u15 Z2411 15),(R Z7043 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3415,Z7627,Z3415,Z3415⟩⟩,⟨⟨Z644,(R (R Z5492 u62 62) u126 126),Z644,Z644⟩,⟨Z1750,Z6662,Z1750,Z1750⟩,⟨Z2609,Z7146,Z2609,Z2609⟩,⟨Z3710,Z7783,Z3710,Z3710⟩⟩,⟨⟨Z935,(R (R (R Z5750 u62 62) u103 103) u126 126),Z935,Z935⟩,⟨Z1970,Z6797,Z1970,Z1970⟩,⟨(R u117 Z2789 117),(R (R Z7296 u13 13) u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3892⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5100 u62 62) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,Z6090,Z1235,Z1235⟩,⟨Z2265,Z6940,Z2265,Z2265⟩,⟨(R u64 Z3058 64),Z7475,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u1 Z389 1),Z5333,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R Z6362 u94 94),Z1490,Z1490⟩,⟨(R Z2450 u79 79),Z7069,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3539,(R (R Z7689 u92 92) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R Z5541 u103 103),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R Z1816 u103 103),Z6723,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2666,(R (R Z7183 u13 13) u108 108),Z2666,Z2666⟩,⟨Z3738,Z7828,Z3738,Z3738⟩⟩,⟨⟨(R u4 Z984 4),(R Z5782 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2003,(R (R Z6834 u92 92) u108 108),Z2003,Z2003⟩,⟨(R u120 Z2901 120),(R Z7328 u13 13),(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5192 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,Z6154,Z1288,Z1288⟩,⟨Z2342,Z6979,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7512 u92 92) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z5388 u62 62) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1569 15),Z6470,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u64 Z2471 64),Z7089,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3583,(R Z7720 u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R Z5669 u106 106),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u68 Z1860 68),Z6746,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,Z7221,Z2716,Z2716⟩,Z3792⟩,⟨⟨(R u117 Z1056 117),Z5815,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),Z6865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R (R Z7353 u13 13) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R (R Z4547 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4666 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R Z5868 u62 62) u126 126),Z1118,Z1118⟩,⟨Z2194,(R Z6901 u13 13),Z2194,Z2194⟩,⟨(R u57 Z2956 57),(R (R Z7389 u13 13) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z5265 u87 87) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1349,(R Z6246 u13 13),Z1349,Z1349⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z7022 u108 108),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3333,(R (R Z7592 u94 94) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z554 4),(R Z5466 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),Z6602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7128 u94 94),Z2560,Z2560⟩,⟨Z3675,(R (R Z7759 u94 94) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z888,(R (R (R Z5723 u62 62) u103 103) u126 126),Z888,Z888⟩,⟨Z1949,(R Z6782 u92 92),Z1949,Z1949⟩,⟨(R u117 Z2749 117),Z7263,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4728,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1154,Z6014,Z1154,Z1154⟩,⟨(R Z2239 u108 108),(R Z6923 u13 13),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3026 121),(R Z7444 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5311 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1398,(R Z6306 u92 92),Z1398,Z1398⟩,⟨Z2415,Z7050,Z2415,Z2415⟩,⟨Z3462,(R Z7646 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5497 u62 62) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1763 u106 106),(R Z6682 u108 108),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,Z7159,Z2623,Z2623⟩,⟨Z3718,Z7791,Z3718,Z3718⟩⟩,⟨⟨Z958,(R Z5756 u106 106),Z958,Z958⟩,⟨Z1974,Z6803,Z1974,Z1974⟩,⟨(R u53 Z2819 53),(R Z7301 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1250 57),Z6110,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2316,Z6946,Z2316,Z2316⟩,⟨Z3072,Z7483,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z422 65),(R Z5364 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u94 94),Z6386,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,Z7073,Z2454,Z2454⟩,⟨Z3546,(R (R Z7693 u92 92) u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5557 u62 62) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1825 4),Z6728,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,(R Z7191 u92 92),Z2681,Z2681⟩,⟨Z3761,(R Z7846 u108 108),Z3761,Z3761⟩⟩,⟨⟨(R u4 Z990 4),Z5789,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2052,(R (R Z6843 u94 94) u108 108),Z2052,Z2052⟩,⟨(R u120 Z2908 120),(R (R Z7333 u13 13) u94 94),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5205 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z6174,Z1305,Z1305⟩,⟨Z2347,(R Z6989 u92 92),Z2347,Z2347⟩,⟨(R u64 Z3221 64),(R Z7518 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5401 u62 62) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u15 Z1573 15),(R Z6502 u92 92),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2476,(R Z7097 u94 94),Z2476,Z2476⟩,⟨Z3589,(R Z7730 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5685 u62 62) u126 126),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u53 Z1879 53),Z6755,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z7234,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩,⟨⟨(R u117 Z1069 117),(R (R Z5826 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z6878,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R (R Z7358 u13 13) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R (R Z4581 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4686 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,Z5962,Z1125,Z1125⟩,⟨Z2210,(R Z6906 u92 92),Z2210,Z2210⟩,⟨(R (R Z2998 u106 106) u126 126),Z7398,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z5274 u87 87) u106 106),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1367,(R (R Z6256 u13 13) u94 94),Z1367,Z1367⟩,⟨Z2403,(R Z7029 u108 108),Z2403,Z2403⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,Z6622,Z1712,Z1712⟩,⟨Z2584,(R Z7133 u94 94),Z2584,Z2584⟩,⟨Z3683,(R Z7764 u94 94),Z3683,Z3683⟩⟩,⟨⟨Z901,(R Z5729 u103 103),Z901,Z901⟩,⟨Z1957,Z6786,Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z7274,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5057 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6046,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2244,(R Z6928 u13 13),Z2244,Z2244⟩,⟨(R u121 Z3036 121),(R Z7450 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),Z5318,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,Z6326,Z1447,Z1447⟩,⟨(R u15 Z2419 15),(R (R Z7057 u13 13) u92 92),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩,⟨⟨(R u14 Z665 14),Z5507,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1782,Z6713,Z1782,Z1782⟩,⟨Z2645,Z7167,Z2645,Z2645⟩,⟨Z3724,Z7804,Z3724,Z3724⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z5766 u62 62) u106 106) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1984,Z6823,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7310 u13 13) u94 94),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R (R (R Z4246 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5162,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R Z6126 u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u13 13),(R Z6960 u92 92),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z7494,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5370 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u14 Z1508 14),(R Z6410 u94 94),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2461,Z7078,Z2461,Z2461⟩,⟨Z3563,(R (R Z7700 u92 92) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z715 15),Z5574,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1834 4),Z6734,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2698 120),Z7198,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3776⟩,⟨⟨(R u68 Z1008 68),Z5797,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u120 Z2068 120),(R Z6851 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2914 57),(R Z7341 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4414 u62 62) u126 126)⟩⟩,⟨⟨⟨Z225,(R Z5215 u87 87),Z225,Z225⟩,⟨Z1313,Z6202,Z1313,Z1313⟩,⟨(R u14 Z2352 14),(R Z6998 u94 94),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3257,(R Z7527 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z512 15),Z5416,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1592,(R Z6526 u92 92),Z1592,Z1592⟩,⟨Z2495,(R Z7107 u92 92),Z2495,Z2495⟩,⟨Z3595,(R (R Z7736 u94 94) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5705 u62 62) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1905 117),Z6760,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),(R Z7242 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3830⟩,⟨⟨Z1087,(R (R Z5837 u62 62) u126 126),Z1087,Z1087⟩,⟨(R Z2131 u106 106),Z6886,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),(R Z7363 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4600⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26919 ok26919)
