import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s31080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 8412526040113757855876) (lf 125356808634426) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1022413883576811558) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 792724800862027814) (lf 1958125) (lf 1958125))) (node (node (lf 1646761) (lf 13825064967) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439694991) (lf 140752723689542) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011731607728) (lf 1153035866433257532) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161191059) (lf 1135006071204577332) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 963883575995449422) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 6493947546356924235790) (lf 135804653084887) (lf 135804653084887)) (lf 2089087)) (node (node (lf 102265185853578) (lf 1135032459483644004) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570810925) (lf 1022420479036063758) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652943757518) (lf 6789095455934860443670) (lf 139652943757518) (lf 139652943757518)) (lf 3244321))) (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 14227865684) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1022424879364341808) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 7674701315354766327856) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 15301910628) (lf 13624369291) (lf 13624369291)) (node (lf 11476983951) (lf 954857685445673004) (lf 11476983951) (lf 11476983951)) (node (lf 12396644407632502259728) (lf 5534689831825006821388) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056403) (lf 7969930296323065118788) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 102263507599418) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 9371981933915436531796) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 1153018271159943182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445881521099733975230)) (node (node (lf 52231030431771) (lf 10603937822) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 1022421578950361108) (lf 8523341855) (lf 8523341855)) (node (lf 1876195) (lf 7305739397988488773654) (lf 1876195) (lf 1876195)) (lf 3391797))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (node (lf 1417387) (lf 16107044954) (lf 1417387) (lf 1417387)) (node (lf 14027415749) (lf 1022439173552586808) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 999895881279586352) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 86870344515614) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 1035926877187604532) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 6936804511016068513804) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 963853893275631750) (lf 1026937272199315540) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 9371981942711529554020) (lf 1531963) (lf 1531963)) (node (lf 8389402715) (lf 6936651393026784149524) (lf 8389402715) (lf 8389402715)) (lf 3211529)) (node (node (lf 999903581552427150) (lf 126455380754476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441185969646010416) (lf 1022425977131155478) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 125909249589412) (lf 999881587628425238) (lf 125909249589412) (lf 125909249589412)) (lf 3375425))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651596) (lf 139654083887216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271347279) (lf 1022425979815510078) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958095) (lf 8191291218610912624696) (lf 1958095) (lf 1958095))) (node (node (lf 663569) (lf 1080958477495304236) (lf 663569) (lf 663569)) (node (lf 12148170899) (lf 1144039658134208566) (lf 12148170899) (lf 12148170899)) (node (lf 972894631594852500) (lf 7010429358823966933006) (lf 972894631594852500) (lf 972894631594852500)) (lf 17181638840)) (node (node (lf 12416393365) (lf 138547391594586) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1022421578413490188) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701855) (lf 1153018271562596372) (lf 69825498701855) (lf 69825498701855)) (lf 3195157)) (node (node (lf 88253503491431971867082756) (lf 12482723894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295834821) (lf 1022439171539320858) (lf 14295834821) (lf 14295834821)) (node (lf 62129454227529) (lf 6789194542823244169252) (lf 62129454227529) (lf 62129454227529)) (lf 3490127)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (node (lf 10847144904496058220550) (lf 139650460008506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 1022421580158320678) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1153022670817132582) (lf 1941675) (lf 1941675))) (node (node (lf 1812045835) (lf 14227767303) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 1134993975838244894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 124808529248336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 140750105673788) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 102263507337270) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 113256140849230) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 7674539167076483022862) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544902529086)) (node (node (lf 2080595983) (lf 1135033558861054054) (lf 2080595983) (lf 2080595983)) (node (lf 139100905971885) (lf 1022435872199081998) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338137) (lf 8191048005539336503318) (lf 6510338137) (lf 6510338137)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 138552693194836) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1022439173015715888) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 1153025970023153712) (lf 7315693613) (lf 7315693613))) (node (node (lf 1206973497100812292) (lf 15435874311) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583311) (lf 1135001672419590188) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595473) (lf 7674512144379207122956) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 936857581124190278) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 1035930177937129530) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 1144031961552732246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 8191201123528620867598) (lf 119311441764553) (lf 119311441764553)) (lf 141304359002353)) (node (node (lf 122606218076311) (lf 131951999451166) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216672799) (lf 1022435872601735188) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 828744801788035094) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 1400995) (lf 15435874400) (lf 1400995) (lf 1400995)) (node (lf 15906513037) (lf 1022421581634715708) (lf 15906513037) (lf 15906513037)) (node (lf 8523735143) (lf 7674692312553558081592) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706443) (lf 1026907585385365534) (lf 13892706443) (lf 13892706443)) (node (lf 16174686353) (lf 9372026952319524274228) (lf 16174686353) (lf 16174686353)) (node (lf 5704933397) (lf 828739304229896204) (lf 5704933397) (lf 5704933397)) (lf 2023639)) (node (node (lf 1677910037) (lf 1144030862511161428) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 9372081023002843512934) (lf 34638576050203) (lf 34638576050203)) (node (lf 191323345518682) (lf 6789140490831622602772) (lf 191323345518682) (lf 191323345518682)) (lf 3326217)) (node (node (lf 794649) (lf 12080037940) (lf 794649) (lf 794649)) (node (lf 13624713411) (lf 124804636934166) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 6936768489915630878746) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205))) (node (node (node (lf 1253511) (lf 10604306462) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 9297933719155262193694) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 124807321288766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 1153043562746331192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 1144008872412823596) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 954865382027067450) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 6051207674188580175886) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 50031738740763) (lf 125351037239303) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 1022435872064864268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 7674692292762348781588) (lf 69825364451407) (lf 69825364451407)) (lf 3326229)) (node (node (lf 95119098552483) (lf 737334) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834058006599) (lf 1022413883442593828) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 7231952429390097743908) (lf 893027) (lf 893027)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 13825212494) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8191183127821809025072) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 14362402902) (lf 9597722763) (lf 9597722763)) (node (lf 12819243179) (lf 6862999537914772619308) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125265038) (lf 140752723837016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811059) (lf 8191291221909447508030) (lf 811059) (lf 811059))) (node (node (lf 10182836929063844724740) (lf 8926216246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 1135020364117311566) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804116066455) (lf 6789140487533087719438) (lf 135804116066455) (lf 135804116066455)) (lf 141304358953183)) (node (node (lf 4228112407) (lf 1144052852743716988) (lf 4228112407) (lf 4228112407)) (node (lf 138551150198956) (lf 140754333843470) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338129) (lf 738672809240461334) (lf 6510338129) (lf 6510338129)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 125358687682646) (lf 11879653541) (lf 11879653541)) (node (lf 5302214723) (lf 140749300523056) (lf 5302214723) (lf 5302214723)) (node (lf 1974509) (lf 8191246178216592326704) (lf 1974509) (lf 1974509))) (node (node (lf 11611021453) (lf 16912449541) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176731369614) (lf 9371972904725949218860) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728595) (lf 6789077436038792790028) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 999913473465630800) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517438318590189256710) (lf 1144016568860000314) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813353) (lf 138546787385434) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 8191210130727875624974) (lf 14564368585) (lf 14564368585)) (lf 3162371)) (node (node (lf 105014031999119) (lf 11543167020) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 1022401787874983958) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 8191201127926667378710) (lf 57731139018789) (lf 57731139018789)) (lf 3277113))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 126459138850916) (lf 12550758539) (lf 12550758539)) (node (lf 1062963874826322060) (lf 1022431477239513148) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 17114734831) (lf 7674701319752812838968) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 94566925910060) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1135020364117164086) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7969930265536739541004) (lf 48933972254741) (lf 48933972254741)) (lf 17249001689)) (node (node (lf 204821) (lf 117656670437462) (lf 204821) (lf 204821)) (node (lf 94905178124558541550600218) (lf 1022398488668962828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034775) (lf 738671709728833556) (lf 53332690034775) (lf 53332690034775)) (lf 3260685)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1022413882771505178) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1153024869035114522) (lf 135805189808295) (lf 135805189808295)) (lf 3162439))) (node (node (node (lf 1253509) (lf 11543830572) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 1035914782559354910) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 1022439174357893188) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 7674728343549600366652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 927840488345157684) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1026922976333529146) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 6936651389728249266190) (lf 52232641372183) (lf 52232641372183)) (lf 2056379)) (node (node (lf 10404368998033136959498) (lf 131948912312327) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4094124077) (lf 140754333827084) (lf 4094124077) (lf 4094124077)) (node (lf 69825364418591) (lf 8191210134026410508308) (lf 69825364418591) (lf 69825364418591)) (lf 3277079)) (node (node (lf 99517413531813) (lf 16107044918) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1022424878559035428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 846766896878944292) (lf 909411) (lf 909411)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 138552290541646) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 140754334040102) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 7674692308155511570480) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 786437) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 8412553061706957799468) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434569) (lf 17181728872) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 1153043563148984382) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 131950321729590) (lf 117110136283283) (lf 117110136283283)) (node (lf 846777897163456660) (lf 1026937269984641108) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798001593970114710) (lf 1153012773601722382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358756543)) (node (node (lf 6375858207) (lf 10603642910) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 1022408384810631188) (lf 4228341791) (lf 4228341791)) (node (lf 6510288977) (lf 7674638250666331865110) (lf 6510288977) (lf 6510288977)) (lf 3375405))) (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1022424879901212728) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 936845486496284720) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370651179753903570950) (lf 17046683653) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 9371783757939645825076) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 6789194529629104635916) (lf 14430150867) (lf 14430150867)) (lf 8523800679)) (node (node (lf 118208171548823) (lf 1035941172919189582) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 1035953265466703968) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107586587) (lf 140747018665998) (lf 6107586587) (lf 6107586587)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 117659287601196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516145) (lf 1022418280549646358) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280612) (lf 8191210135125922136086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723))) (node (node (node (lf 139271) (lf 3539325) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 131956831289446) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 138001326604348) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7674728341350577111096) (lf 16040911055) (lf 16040911055))) (node (node (lf 139277) (lf 94566926204972) (lf 139277) (lf 139277)) (node (lf 3959840803) (lf 1135024762163740726) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530389) (lf 6124985643284297842702) (lf 119311307530389) (lf 119311307530389)) (lf 17181884632)) (node (node (lf 729113) (lf 125353251864666) (lf 729113) (lf 729113)) (node (lf 105016045559963) (lf 1022408384273760268) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001999) (lf 7305703368091958116372) (lf 53332690001999) (lf 53332690001999)) (lf 3244303)) (node (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1022424877887946778) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 8191327230915257237530) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663))) (node (node (node (lf 1384593) (lf 442375) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 927828390697353246) (lf 130304812916909) (lf 130304812916909)) (node (lf 131406606508239) (lf 1022431477910601798) (lf 131406606508239) (lf 131406606508239)) (node (lf 1153054011731837136) (lf 1153030368875036732) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1812127763) (lf 1026919680013271092) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 9298185936127558189114) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 7674521152677973508110) (lf 122610110882003) (lf 122610110882003)) (lf 140754468946156)) (node (node (lf 102815008776331) (lf 1035953267547095140) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860077) (lf 1022407284896333838) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 8191327227616722354196) (lf 140202699579599) (lf 140202699579599)) (lf 3195163)) (node (node (lf 6641602578041397330052) (lf 116560715481146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1022439172210409508) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 7674728330355460833316) (lf 811051) (lf 811051)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1022418281623388198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 1153018272770555942) (lf 1941731) (lf 1941731))) (node (node (lf 7379454317793767374980) (lf 13825531982) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 86867861782558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491847) (lf 140754334302278) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011597390000) (lf 8191327249606954909756) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10403111059) (lf 1144013270325116980) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 963883576398102606) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 6789095451536813932558) (lf 122610110881943) (lf 122610110881943)) (lf 69826975096895)) (node (node (lf 102264984453258) (lf 1144039658604183652) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 1022424877082640398) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609909481630) (lf 7010456384819777716246) (lf 122609909481630) (lf 122609909481630)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 125358553464916) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1022425978875985968) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7969849220534656024624) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 15301640199) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819193999) (lf 9298113870836938735660) (lf 12819193999) (lf 12819193999)) (node (lf 12396716473473078722576) (lf 6124985642184786214924) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056371) (lf 936856481612562500) (lf 2056371) (lf 2056371))) (node (node (lf 954862087049461892) (lf 1026922978548154426) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 9372081013107238862932) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 8191183109130111352846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9445881521099197104318)) (node (node (lf 52228882882575) (lf 10603986974) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148511) (lf 1022424877485293588) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892579) (lf 7674674279463350894614) (lf 1892579) (lf 1892579)) (lf 3424565))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 16912449626) (lf 11611234467) (lf 11611234467)) (node (lf 14027415693) (lf 124806918635576) (lf 14027415693) (lf 14027415693)) (node (lf 7584211047) (lf 1153043562209460272) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 837756401035460638) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 1135006070466150452) (lf 11879686289) (lf 11879686289)) (node (lf 963886882651390098) (lf 7010591487311040937996) (lf 963886882651390098) (lf 963886882651390098)) (lf 7986667575)) (node (node (lf 963857191877664902) (lf 1026937269984591879) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638710399003) (lf 9372026978707803340900) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389353557) (lf 7010438369321756573716) (lf 8389353557) (lf 8389353557)) (lf 3227913)) (node (node (lf 253977) (lf 131952938975276) (lf 253977) (lf 253977)) (node (lf 1597507) (lf 1022431474689376278) (lf 1597507) (lf 1597507)) (node (lf 1062975421309026468) (lf 140747555536918) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408193))) (node (node (node (lf 598041) (lf 3473791) (lf 598041) (lf 598041)) (node (lf 90673421238059478307602444) (lf 139654889193596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784527) (lf 1022431477373730878) (lf 52232238784527) (lf 52232238784527)) (node (lf 1974385) (lf 936849884542795832) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 1135001673023848492) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1135033558256894006) (lf 12550824099) (lf 12550824099)) (node (lf 117112082825364) (lf 7674512145478718750734) (lf 117112082825364) (lf 117112082825364)) (lf 2056315)) (node (node (lf 14563877013) (lf 139646903238746) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 1022424876948422668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 7674674278363839266836) (lf 52232909938767) (lf 52232909938767)) (lf 3227925)) (node (node (lf 88255274378863047984037892) (lf 13825065014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 124804905369626) (lf 15369674949) (lf 15369674949)) (node (lf 13282128667113555558440) (lf 6936768495413189017636) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 10847144912192706764806) (lf 116562057658446) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8486466157489704943750) (lf 1022424878693253158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 1153024869840420902) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 14228185172) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 1144001175227203614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 140752723771472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974947) (lf 7674728344649111994430) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 113258623778870) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1135020364117262414) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 8191048001141289992206) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902398014)) (node (node (lf 4228112411) (lf 1135033558995271782) (lf 4228112411) (lf 4228112411)) (node (lf 103916332548268) (lf 1022439170734014478) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510338129) (lf 693636812966674454) (lf 6510338129) (lf 6510338129)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 139652204838996) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 124806381764656) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 7674728336952530599984) (lf 8389500973) (lf 8389500973))) (node (node (lf 1206988890464952324) (lf 15436144742) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 855780697633505422) (lf 1135001672419639340) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16174948553) (lf 8191020978444014092300) (lf 16174948553) (lf 16174948553)) (node (lf 1126035161941164210) (lf 8191327260602071187536) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 30238650327059) (lf 1080966174076698682) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 1135024762163822678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384981) (lf 1153024868229808142) (lf 14564384981) (lf 14564384981)) (lf 17249067249)) (node (node (lf 105014032031887) (lf 138549069316126) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 1022439171136667668) (lf 12819325087) (lf 12819325087)) (node (lf 64328745951333) (lf 1153022669743390742) (lf 64328745951333) (lf 64328745951333)) (lf 3424567))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 1532075) (lf 16107044960) (lf 1532075) (lf 1532075)) (node (lf 15906414733) (lf 1022424880169648188) (lf 15906414733) (lf 15906414733)) (node (lf 7449927759) (lf 8191201146618365050936) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892837519) (lf 1035914784640122910) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833321) (lf 9372080995515052818484) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 7010609501709550452748) (lf 46734814781461) (lf 46734814781461)) (lf 17114783975)) (node (node (lf 204823) (lf 1144030862645379156) (lf 204823) (lf 204823)) (node (lf 32439015923739) (lf 9372081028500401651824) (lf 32439015923739) (lf 32439015923739)) (node (lf 191323345469524) (lf 6936714443421567451156) (lf 191323345469524) (lf 191323345469524)) (lf 3178765)) (node (node (lf 794641) (lf 102266661453876) (lf 794641) (lf 794641)) (node (lf 14161584323) (lf 140752723296278) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8191147086930162090010) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973))) (node (node (node (lf 1384583) (lf 11543085061) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 1022425980218163268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992432) (lf 7305766440476973973564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 98964972421172) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 9371900854828492554298) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775720983) (lf 6124994650483552600078) (lf 52232775720983) (lf 52232775720983)) (lf 1007675)) (node (node (lf 50031738707987) (lf 125353386082400) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 1022439170599796748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909873183) (lf 7969840197942238478356) (lf 52232909873183) (lf 52232909873183)) (lf 3162391)) (node (node (lf 99517413499043) (lf 786486) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 1022418281489170468) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007725) (lf 7674674287159932289060) (lf 1007725) (lf 1007725)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 125358150811726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1022439172344627238) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 828759095439196208) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 737285) (lf 10403029131) (lf 10403029131)) (node (lf 11879669903) (lf 9371756731943835041836) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092016033906830) (lf 124809468772446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 679987) (lf 936853183077679166) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 8926265398) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 846777897163571348) (lf 1144027563506270286) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798002144061571270) (lf 8191093037137563779086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304358953151)) (node (node (lf 6375596055) (lf 1144052852877934716) (lf 6375596055) (lf 6375596055)) (node (lf 138551150149804) (lf 1022399588717477908) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510288977) (lf 7305658333195195957270) (lf 6510288977) (lf 6510288977)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 126458199326806) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 140754334122032) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 1153030368069730352) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 16912523388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731336846) (lf 9371981911925203976236) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5839167571) (lf 8191093036038052151308) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 1153043564356943952) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546404981246148614) (lf 1144016568994218042) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 139646433230938) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 1153030365788028942) (lf 14564368537) (lf 14564368537)) (lf 3195139)) (node (node (lf 122606218043535) (lf 102266124582956) (lf 122606218043535) (lf 122606218043535)) (node (lf 139650796044446) (lf 1022407285433204758) (lf 139650796044446) (lf 139650796044446)) (node (lf 64328745918533) (lf 1153024868766679062) (lf 64328745918533) (lf 64328745918533)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 131956697071716) (lf 1417261) (lf 1417261)) (node (lf 129756332376204) (lf 1022435875286089788) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175194319) (lf 8191210153817619808312) (lf 16175194319) (lf 16175194319))) (node (node (lf 139279) (lf 837764097616855084) (lf 139279) (lf 139279)) (node (lf 3691421747) (lf 116554273030198) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 8191327223218675843084) (lf 5704818709) (lf 5704818709)) (lf 17249001657)) (node (node (lf 3825410069) (lf 1080981567239487574) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 1022399588180606988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 6789194534027151147028) (lf 53332690034767) (lf 53332690034767)) (lf 3326221)) (node (node (lf 11476967587) (lf 12080332852) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1022418280818081818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 8191210137324945391642) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211591))) (node (node (node (lf 1384581) (lf 12080685108) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 837756398552432670) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945543) (lf 124807723941956) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419363537) (lf 7969876248729490063420) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1543675923) (lf 954862085975212084) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 1135009369001033786) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 7010438366023221690382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 139646433230853) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8389107771) (lf 1022398488803180558) (lf 8389107771) (lf 8389107771)) (node (lf 69825364353055) (lf 882786897804951572) (lf 69825364353055) (lf 69825364353055)) (lf 3293463)) (node (node (lf 125905692598437) (lf 16912449590) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1022425978070679588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 1153024869706203172) (lf 909387) (lf 909387)) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 139651802185806) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1022418282294476848) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 8191201142220318539824) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 1089632) (lf 11476787339) (lf 11476787339)) (node (lf 16040583345) (lf 9297996777246626889772) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192783) (lf 17181925480) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 140750239891518) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 138547391594550) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796951) (lf 1026937269984690260) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 6789194530728616263694) (lf 1777753) (lf 1777753)) (lf 140204310257855)) (node (node (lf 17044242358287) (lf 102265185058846) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 1022413882368851988) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 8191147084731138834454) (lf 1859683) (lf 1859683)) (lf 3391789))) (node (node (node (lf 303109) (lf 3359091) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 786522) (lf 3959791659) (lf 3959791659)) (node (lf 1663115) (lf 1022425979412856888) (lf 1663115) (lf 1663115)) (node (lf 2072813) (lf 1153035865627951152) (lf 2072813) (lf 2072813))) (node (node (lf 9961593089371192508422) (lf 17046741118) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703081) (lf 8486430114392524308532) (lf 7583703081) (lf 7583703081)) (node (lf 14295916739) (lf 7674638245168773726220) (lf 14295916739) (lf 14295916739)) (lf 8523800663)) (node (node (lf 118208171532435) (lf 1135020364721520718) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 1144039658134208608) (lf 12416622761) (lf 12416622761)) (node (lf 6107521051) (lf 5682272796012252938260) (lf 6107521051) (lf 6107521051)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 11543461932) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499769) (lf 1022420479572934678) (lf 499769) (lf 499769)) (node (lf 107598382910851810972958756) (lf 8191291199919214952470) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3506491))) (node (node (node (lf 335879) (lf 3359103) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 138553901154406) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784587) (lf 140752723607612) (lf 52232238784587) (lf 52232238784587)) (node (lf 1958119) (lf 882806689014251576) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 94566926254124) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 1144031961552699446) (lf 3959840787) (lf 3959840787)) (node (lf 119311307415701) (lf 6493920524759159963662) (lf 119311307415701) (lf 119311307415701)) (lf 17181884600)) (node (node (lf 10268893333) (lf 125353386082394) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648939) (lf 1022413881831981068) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701911) (lf 7674638249566820237332) (lf 69825498701911) (lf 69825498701911)) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 131953475846196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910847266820) (lf 1022425977399590938) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 62129454243941) (lf 999883786651680794) (lf 62129454243941) (lf 62129454243941)) (lf 3408207))) (node (node (node (lf 1646737) (lf 1105974) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 927828391100006430) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945487) (lf 1022435875957178438) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153054011731837104) (lf 7969930291925018607676) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 1026919680147488820) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 9371972912422530613306) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 7969669057857863204878) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606910140)) (node (node (lf 837756402512576650) (lf 1035953267681312868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074925) (lf 1022408384407977998) (lf 4094074925) (lf 4094074925)) (node (lf 122609976598687) (lf 999880488116797460) (lf 122609976598687) (lf 122609976598687)) (lf 3244315)) (node (node (lf 8412490009117514285188) (lf 117660227125306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 124805576458276) (lf 118211393151171) (lf 118211393151171)) (node (lf 1007659) (lf 7969876235535350530084) (lf 1007659) (lf 1007659)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 56628540153895) (lf 131953878499386) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1022420480646676518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 6936804525309719674918) (lf 2056429) (lf 2056429))) (node (node (lf 1138699) (lf 14227767301) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1026907583170691102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439662223) (lf 1022435876628267088) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 1153040264479834172) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1144013269854748679) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 8412679181188222074958) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 7010456380421731205134) (lf 119311441649815) (lf 119311441649815)) (lf 69826438225983)) (node (node (lf 1302559) (lf 1144039658134208519) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 1022425976594284558) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943757470) (lf 7231817313704694988822) (lf 139652943757470) (lf 139652943757470)) (lf 3326241))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 126458065109076) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1022431476434206768) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 8191210149419573297200) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 9371900847131911159852) (lf 12819161231) (lf 12819161231)) (node (lf 16174948559) (lf 6493920523659648335884) (lf 16174948559) (lf 16174948559)) (node (lf 1859795) (lf 972885278631592004) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813060) (lf 1026922978682372154) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424633159703) (lf 117654187360342) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438467608) (lf 828740403741523982) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9408965512754617893054)) (node (node (lf 87421577519247) (lf 125354929586206) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 1022425976996937748) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7969822184643240591382) (lf 1859779) (lf 1859779)) (lf 3473717))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 17046683738) (lf 12550774955) (lf 12550774955)) (node (lf 13624713357) (lf 140752723574840) (lf 13624713357) (lf 13624713357)) (node (lf 8523751535) (lf 140749300367408) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671480971) (lf 86870344810526) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 9371972909123995729972) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7305739392490930634764) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 963857191810515078) (lf 1080980467727859796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064422427) (lf 9372081021903331885156) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402709) (lf 8191029990041315360788) (lf 8389402709) (lf 8389402709)) (lf 3260681)) (node (node (lf 253969) (lf 138550008840236) (lf 253969) (lf 253969)) (node (lf 4765294659) (lf 1022435872735952918) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1153012774407028762) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 6862963501421172195358) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 1022435875420307518) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722695729) (lf 8191327247407931654200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879456911) (lf 1135001673158066220) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 1144040757645852726) (lf 12550824083) (lf 12550824083)) (node (lf 118761551593620) (lf 8191020979543525720078) (lf 118761551593620) (lf 118761551593620)) (lf 1024123)) (node (node (lf 14564139161) (lf 139647037456474) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 1022425976460066828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 828743702276407316) (lf 69825364451415) (lf 69825364451415)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 14227767350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 140752723329050) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960214593576) (lf 792723701350400036) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 11342766243) (lf 117661569302606) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 6936804530807277813808) (lf 2056431) (lf 2056431))) (node (node (lf 2885902347) (lf 14362001413) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488437388) (lf 8486529181489698734110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 1022439175700070488) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 1153029269497610302) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 116557158711350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1144027563506221134) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 693632414920163342) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544365527102)) (node (node (lf 6375596059) (lf 1144040758250029158) (lf 6375596059) (lf 6375596059)) (node (lf 1135011022429913260) (lf 124804100063246) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 794719) (lf 1153006177068728342) (lf 794719) (lf 794719)) (lf 3260709))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 14362034262) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 140749300326448) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 882802290967740464) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940491) (lf 16107044871) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176731369638) (lf 1144008871808598060) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16174948497) (lf 6051207673089068548108) (lf 16174948497) (lf 16174948497)) (node (lf 8389566565) (lf 972891875701358672) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 1135009369605242938) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1144031961552781398) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 7674701296663068655630) (lf 14564384969) (lf 14564384969)) (lf 17249050865)) (node (node (lf 122606218076303) (lf 139648580960286) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 124804502716436) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483077) (lf 7010609507207108591638) (lf 64328477483077) (lf 64328477483077)) (lf 3522871))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 1400971) (lf 16912449632) (lf 1400971) (lf 1400971)) (node (lf 129756332376260) (lf 1022425979681292348) (lf 129756332376260) (lf 129756332376260)) (node (lf 8523735119) (lf 846777891995222072) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600770206283894702214) (lf 1134993976442454046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833297) (lf 102261024309302) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385285) (lf 7674692288364302270476) (lf 5973385285) (lf 5973385285)) (lf 17114783959)) (node (node (lf 3825410071) (lf 117656670388310) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 15234719848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 191323345518676) (lf 7231862348601457147924) (lf 191323345518676) (lf 191323345518676)) (lf 3195149)) (node (node (lf 1297089471254298640) (lf 113261777895476) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 13624729795) (lf 1022407285701640218) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1153018271965249562) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293509))) (node (node (node (lf 1646727) (lf 11543814188) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 9371756724247253647390) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 1022431477776384068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510795824) (lf 7674701321951836094524) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 98965106638900) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 963872581281824826) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 6493929531958414721038) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 50031738707979) (lf 126450683084807) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 124803965845516) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 846758100785922068) (lf 69825364451359) (lf 69825364451359)) (lf 3211543)) (node (node (lf 125905692565667) (lf 15301640246) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 1022420480512458788) (lf 56630687883331) (lf 56630687883331)) (node (lf 893003) (lf 828752498369429540) (lf 893003) (lf 893003)) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 126457662455886) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 124805710676006) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1153022671488221232) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 1089626) (lf 11476770955) (lf 11476770955)) (node (lf 12819243175) (lf 1144008871808253996) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 140752723886174) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8191327250706466537534) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645284720644) (lf 125353251864630) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 828761849185206420) (lf 9371981930616901648462) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 738668411193950222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358887647)) (node (node (lf 4228112399) (lf 94568603549726) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 1022401787740766228) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 6936768487716607623190) (lf 794713) (lf 794713)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 131955757547606) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 1022420481854636088) (lf 5302214667) (lf 5302214667)) (node (lf 16980484325) (lf 7969930285327948841008) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 16912449543) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 9372080991117006307372) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6107603027) (lf 738667311682322444) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 1153043564893814872) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546408279848181766) (lf 113258623877198) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655833) (lf 1035953265466703962) (lf 3825655833) (lf 3825655833)) (node (lf 977398781112287384) (lf 7969930266636251168782) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227907)) (node (node (lf 122608365592727) (lf 113261241024556) (lf 122608365592727) (lf 122608365592727)) (node (lf 516157) (lf 1022408384944848918) (lf 516157) (lf 516157)) (node (lf 64328208785445) (lf 7674701301061115166742) (lf 64328208785445) (lf 64328208785445)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 138553766936676) (lf 33538393350181) (lf 33538393350181)) (node (lf 129755929673868) (lf 1022439173821022268) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974511) (lf 855785091249979448) (lf 1974511) (lf 1974511))) (node (node (lf 3288473615) (lf 837764097751072812) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1144030862041055286) (lf 3959857203) (lf 3959857203)) (node (lf 7852433429) (lf 5534689832924518449166) (lf 7852433429) (lf 7852433429)) (lf 16577667257)) (node (node (lf 5972893717) (lf 1135024762768031830) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1022401787203895308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701915) (lf 6936768486617095995412) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 12013838499) (lf 12080382004) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1022420479841370138) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 8191291202118238208026) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260743))) (node (node (node (lf 1646725) (lf 12080701492) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 9297996769550045495326) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 140752723673156) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 1153029269363392572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1812111379) (lf 98964972716084) (lf 1812111379) (lf 1812111379)) (node (lf 93089501971846011145191444) (lf 1144016568389992506) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 7231799294908138962958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675347516)) (node (node (lf 10404369013426501148682) (lf 139646903238752) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 33539064504365) (lf 1022399588314824718) (lf 33539064504365) (lf 33539064504365)) (node (lf 105784551419033653416149022) (lf 8191291198819703324692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326231)) (node (node (lf 125906229469349) (lf 17046683702) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1022431475628900388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 8191210142822503530532) (lf 909355) (lf 909355)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 117661971955796) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1022420481317765168) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 846773493948710960) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 786439) (lf 13624270987) (lf 13624270987)) (node (lf 16040468623) (lf 9371783753541599313964) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192777) (lf 6493893502061884063756) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 7674737355146901635140) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 139646903238710) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 1144030862041153620) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 6936768483318561112078) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099734106334)) (node (node (lf 34636696870935) (lf 113260301500446) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 1022418280415428628) (lf 4228309023) (lf 4228309023)) (node (lf 827491) (lf 1153018271696814102) (lf 827491) (lf 827491)) (lf 3457325))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 15301640282) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 1022431476971077688) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 8191327243009885143088) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593097067841052678) (lf 17046683655) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7583703057) (lf 9298086853637220974644) (lf 7583703057) (lf 7583703057)) (node (lf 14295916691) (lf 8191147079233580695564) (lf 14295916691) (lf 14295916691)) (lf 8523800631)) (node (node (lf 711652314142883974) (lf 116557158760532) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 1144046255204073568) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825607806998102042) (lf 6051207677487115059220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3383707)) (node (node (lf 999903581552459926) (lf 11543511084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499761) (lf 1022421579084578838) (lf 499761) (lf 499761)) (node (lf 129757741859012) (lf 936831192845123606) (lf 129757741859012) (lf 129757741859012)) (lf 3522875))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 90671650296583557193433100) (lf 139653412798566) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784583) (lf 140754334220348) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718415) (lf 7969885253729721565240) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 1026915281966759980) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 125351037239350) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708356) (lf 6789068429939049660430) (lf 118761551708356) (lf 118761551708356)) (lf 140753998905528)) (node (node (lf 12416393367) (lf 126452763508826) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1022418279878557708) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001951) (lf 8191147083631627206676) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 1022431474957811738) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 1153043560733065242) (lf 57731273498665) (lf 57731273498665)) (lf 3440975))) (node (node (node (lf 1384601) (lf 12483338298) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 954849988461625374) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 1022439174492110918) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919390896) (lf 8191291220809935880252) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 9372026955618059157562) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 8191029986742780477454) (lf 119311441748119) (lf 119311441748119)) (lf 140754468946108)) (node (node (lf 86871821664394) (lf 1080989263820882020) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107765) (lf 1022413881966198798) (lf 8389107765) (lf 8389107765)) (node (lf 140202699579551) (lf 1153043560330412052) (lf 140202699579551) (lf 140202699579551)) (lf 3178785)) (node (node (lf 8412526037914533249156) (lf 12482986042) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 140752723410980) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 936838889426518052) (lf 614443) (lf 614443)) (lf 3391835))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 10846928731713944436742) (lf 138550948364346) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486466154191170060422) (lf 1130506871703568422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 828753597881057318) (lf 1941707) (lf 1941707))) (node (node (lf 1006739467) (lf 14228168788) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1026907583170740254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491791) (lf 1022439175163199568) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 1153043563014766652) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 1144013270459334708) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9371909873022863589454) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 7231817309306648477710) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902529118)) (node (node (lf 2080595991) (lf 1144039658738401380) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021037) (lf 1022431474152505358) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943691934) (lf 7674539171474529533974) (lf 139652943691934) (lf 139652943691934)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 131955623329876) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1022435874480783408) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 855780693203468336) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652990688889487364) (lf 15436128358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040386703) (lf 94564443177004) (lf 16040386703) (lf 16040386703)) (node (lf 14027448465) (lf 6789068428839538032652) (lf 14027448465) (lf 14027448465)) (node (lf 1859763) (lf 999906876395864132) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1035930177802911802) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1135024762163773526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210304249880) (lf 7674692289463813898254) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249067261)) (node (node (lf 105014032031895) (lf 126454441230366) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705567) (lf 1022431474555158548) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 8191183113528157863958) (lf 1859747) (lf 1859747)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 15301640288) (lf 11611234443) (lf 11611234443)) (node (lf 14027366541) (lf 140754334187576) (lf 14027366541) (lf 14027366541)) (node (lf 7584211023) (lf 7010609525898806263864) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124955787) (lf 86870344859678) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686377) (lf 9371981916323250487348) (lf 16174686377) (lf 16174686377)) (node (lf 5704933445) (lf 8191183108030599725068) (lf 5704933445) (lf 5704933445)) (lf 2023655)) (node (node (lf 1253401) (lf 1135023663256404052) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 9372026979807314968678) (lf 34638576115739) (lf 34638576115739)) (node (lf 191321466421332) (lf 6493947549655459119124) (lf 191321466421332) (lf 191321466421332)) (lf 3293449)) (node (node (lf 794655) (lf 139649520484396) (lf 794655) (lf 794655)) (node (lf 13356277955) (lf 1022439171270885398) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 6789194537325686030362) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 774706003769131038) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 1022439173955239998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 999900279326097464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 1144008872278605868) (lf 14026940559) (lf 14026940559)) (node (lf 837768498751226002) (lf 1144052852273938486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 5682272792713718054926) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 1269787) (lf 125353251864672) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1022431474018287628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938719) (lf 7231970434992514236436) (lf 52232909938719) (lf 52232909938719)) (lf 3293461)) (node (node (lf 88255274414894044227608580) (lf 14362001462) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 1022408385884373028) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1153018272636338212) (lf 909421) (lf 909421)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 13825163342) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 1022431475763118118) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7674674293757002055728) (lf 1958091) (lf 1958091))) (node (node (lf 5033385995) (lf 14362001415) (lf 5033385995) (lf 5033385995)) (node (lf 11879669927) (lf 9371972897029367824414) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125297806) (lf 124809066119256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 7969930293024530235454) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 117656670355510) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1080977167783559246) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 1153006176531857422) (lf 135804653068439) (lf 135804653068439)) (lf 115457101795695841518534718)) (node (node (lf 2080563215) (lf 1135039056419192944) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198964) (lf 140752723230734) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510338137) (lf 6789140491931134230550) (lf 6510338137) (lf 6510338137)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 14362083414) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 140752723509296) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1153029268558086192) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 16107233392) (lf 11610988683) (lf 11610988683)) (node (lf 1071953479747289230) (lf 9298185928430976794668) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080978823360086160) (lf 6493929530858903093260) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566549) (lf 1153040265822011472) (lf 8389566549) (lf 8389566549))) (node (node (lf 84022336846697872777953286) (lf 1135009369739460666) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655861) (lf 9372081014206750490710) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 7969849201842958352398) (lf 14564384921) (lf 14564384921)) (lf 141304291885296)) (node (node (lf 122608365592731) (lf 98967589650476) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866527) (lf 140752723279892) (lf 140200551866527) (lf 140200551866527)) (node (lf 64328477483045) (lf 7674692293861860409366) (lf 64328477483045) (lf 64328477483045)) (lf 3178809))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 17046683744) (lf 12550758563) (lf 12550758563)) (node (lf 114362766885004) (lf 1130512370738184252) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194343) (lf 1153024871048380472) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 810742499852582956) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 1135009369000722486) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973385237) (lf 1153024868095590412) (lf 5973385237) (lf 5973385237)) (lf 16577781975)) (node (node (lf 5972893719) (lf 117656804606038) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 1022395190134030348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 7674584206371291693076) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 2617548835) (lf 116560312827956) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1022408385213284378) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7010609509406131847194) (lf 131407143297191) (lf 131407143297191)) (lf 3342661))) (node (node (node (lf 1187973) (lf 11543085063) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 86867861487646) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 1022435875822960708) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 1153025970828460092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936845489248256140) (lf 837768495797583924) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286613) (lf 102261024571450) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470535) (lf 6789077437138304417806) (lf 52232641470535) (lf 52232641470535)) (lf 2089211)) (node (node (lf 10404224882845061103626) (lf 131950321729632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124085) (lf 140752723214348) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418639) (lf 1153024868632461332) (lf 69825364418639) (lf 69825364418639)) (lf 3227927)) (node (node (lf 125906229436579) (lf 15435874358) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 1022421580024102948) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 7674692301558441803812) (lf 892971) (lf 892971)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 131955220676686) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 140752723427366) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7010609521500759752752) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 1106010) (lf 13624254603) (lf 13624254603)) (node (lf 11879637135) (lf 837764095133827116) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412361) (lf 17180721251) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 972881980096708670) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 126452763508790) (lf 117108257235091) (lf 117108257235091)) (node (lf 846776247694688404) (lf 116554675732564) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076770979996205891734) (lf 6494001589552452780046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358887615)) (node (node (lf 6375596047) (lf 98966650126366) (lf 6375596047) (lf 6375596047)) (node (lf 4228341815) (lf 1022407285298987028) (lf 4228341815) (lf 4228341815)) (node (lf 794705) (lf 7231916392896497319958) (lf 794705) (lf 794705)) (lf 3309863))) (node (node (node (lf 106501) (lf 3506545) (lf 106501) (lf 106501)) (node (lf 828759099802173604) (lf 138552827412566) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695947) (lf 1022421581366280248) (lf 1695947) (lf 1695947)) (node (lf 1941733) (lf 8191291214212866113584) (lf 1941733) (lf 1941733))) (node (node (lf 9961376916589078724614) (lf 16912539772) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 837768493180338228) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1153011673955860492) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 140752387375198) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 1026933973664432206) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 1144052852273938522) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 1153040261392826382) (lf 6376087579) (lf 6376087579)) (lf 3416479)) (node (node (lf 122608365592719) (lf 116559775957036) (lf 122608365592719) (lf 122608365592719)) (node (lf 516153) (lf 1022413882503069718) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280644) (lf 7969849206241004863510) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 139653278580836) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332327052) (lf 124807187071036) (lf 129756332327052) (lf 129756332327052)) (node (lf 17114718439) (lf 1153025970560024632) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 954857687928700972) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 1035945568885194806) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 5682263785514463297550) (lf 119311307530437) (lf 119311307530437)) (lf 17248755897)) (node (node (lf 466969) (lf 8926265434) (lf 466969) (lf 466969)) (node (lf 105016045559987) (lf 1022407284762116108) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034719) (lf 7231916391796985692180) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (node (lf 11953868501719538221060) (lf 1022421579353014298) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071983720075411622) (lf 1153035864151556122) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293511))) (node (node (node (lf 1253521) (lf 1089590) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 9371783745845017919518) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 140754334285892) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419117745) (lf 7674737350748855124028) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570207763) (lf 98964972765236) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 8486529196882861523002) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 7305586271203111387150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224653501)) (node (node (lf 102815008776339) (lf 139647037456480) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 1022401787338113038) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 936830093333495828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395)) (node (node (lf 125906229502117) (lf 113262180548666) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 1022435873675477028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 1153025969217847332) (lf 811083) (lf 811083)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 14227816532) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022421580829409328) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1153024870511509552) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 1106016) (lf 11476885643) (lf 11476885643)) (node (lf 12819194023) (lf 954857685043019820) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192721) (lf 7674485122781442850828) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056419) (lf 891820485338775620) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 954865384510095418) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930775) (lf 9371972926716181774420) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 7674638246268285353998) (lf 53332287348809) (lf 53332287348809)) (lf 9445881521099734106302)) (node (node (lf 52228882915343) (lf 116558836432926) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 1022420479438716948) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 6936804516513626652694) (lf 843875) (lf 843875)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 3959775243) (lf 15435874394) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 1022435875017654328) (lf 13893197963) (lf 13893197963)) (node (lf 1941677) (lf 1153040263674527792) (lf 1941677) (lf 1941677))) (node (node (lf 10671497359) (lf 17046757502) (lf 10671497359) (lf 10671497359)) (node (lf 11216124826914660876304) (lf 9371900851529957670964) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1153018271025725452) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 116557158809684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 1144052852273938528) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510305365) (lf 6789077440436839301140) (lf 6510305365) (lf 6510305365)) (lf 3178761)) (node (node (lf 999903581552459918) (lf 125355869110316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 466993) (lf 1022424877619511318) (lf 466993) (lf 466993)) (node (lf 129757741858980) (lf 1153035863883120662) (lf 129757741858980) (lf 129757741858980)) (lf 3350935))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 138554572243056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1022424880303865918) (lf 44535523106831) (lf 44535523106831)) (node (lf 2089199) (lf 8191246182614638837816) (lf 2089199) (lf 2089199))) (node (node (lf 401425) (lf 1035922481221517356) (lf 401425) (lf 401425)) (node (lf 12148170915) (lf 1035953265466703926) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708308) (lf 6936642382528994508814) (lf 118761551708308) (lf 118761551708308)) (lf 16510550200)) (node (node (lf 14563877015) (lf 131950321729626) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 1022420478901846028) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 792714905257377812) (lf 69825498701903) (lf 69825498701903)) (lf 3178773)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 1022435873004388378) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243913) (lf 140747823972378) (lf 62129454243913) (lf 62129454243913)) (lf 3457359))) (node (node (node (lf 1646745) (lf 12483354682) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 954849988864278558) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439695047) (lf 124807858159686) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107209818288) (lf 936852083566051388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013707411) (lf 1035926879402246196) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 9372080998813587701818) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1153003977508569102) (lf 122610110881991) (lf 122610110881991)) (lf 139105000063164)) (node (node (lf 102265185853586) (lf 1135032459349426276) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389107757) (lf 1022418280012775438) (lf 8389107757) (lf 8389107757)) (node (lf 140202699514015) (lf 6493947550754970746902) (lf 140202699514015) (lf 140202699514015)) (lf 3211553)) (node (node (lf 8412526040113556504708) (lf 12483035194) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 140754334023716) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 6789194543922755797030) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p31080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a596c4ff0a0a0702594c8e50a491fc63f8876b90961daa41ec853107a1a523b0c0650e8221343b0811291ab073446a876e96072c0c0898b0d8fe62c1e4268760960710642934b018dc61d02567c0f30261154e56785510aa615545834acf959e2c4c2b18b2c959f15942b48b02955f2c242b78b2495332ca42ac8b0c9317156c2af8b008e9b057c09e417582ea1d32497c407092524a619488610f5721243d549258d6a20fe424883f0d291e8642987a08feb211c3fa49018efa23be425875491cb1fd446ac8470f011e261cd839f159d1b8e426874c8b7b16f454c869f0d2e183433d86790db63f3411a80ed0dc623540418f0b00ae17543c4898a8dc71b8c46ac043008a326c5ff85b118ed1b8e07686970db608d415b8fcd01063c2c306869f0d2e175402b86ad0c4e1b6c19686ef0dc61bc43c48929131a0dcc1cd83c11ee61bd23c4cc9b1832171c64145bd95321a7c34b860d0f123f34492867b0cf216f436d85bf046a03b402280831e1623943788c5d06fe0df41b988d503ee23ba472c60d0d3e1a5c2ea80570de2262c4978aaf06e20dbc47281f712012abe62c8c070b8e313a492ca990c1a311c49282350cf52a6634b860d0cf2260621686d8924b1e244928c5d077a30ca492cfcd0f121bc44c08c5d06fe0dcc54c892512462dc24c0cfcd0f121bc457c897f1302020c1668aaf06e23172623c78918ba0eec6234fcd8d2e1b640b286da8f131a5c3c486da92b71d34426876c92b3256c4ac8082960b15942b48b0492d7259c4b580829f9701940f18fc99dd21d027e3cf1909bd3f162098fc38a4e1d1603287450fed3efe03284a31f7e1d0a7e0c41d02b2166429384a30fea3efe42387e696e30b3404147898d2e1834331867b0cf21b6411a80ed085a059464d8fbf04a609dc1388b7117fe00dc1118fc10bca207c426878903ce0ba419f4fc1882a106c6418c7700ae01140414fbf8de20e427dec05105691e2e423878a9f77260c4c380829f73039c0414ebf9d7e0f020c0c165010505fe0c0802902fd3ece1a88fb30a793ede10f81e09f6b0b941718f549eb31bbc32f8f589f671ef43e388049f631bbc36586570e3d3ebe37583a51ee13eb611d823d03c11fb642487ec9f5720443f04ec18c8a159435d8ec09f53059411a8fa781da020a7d2c7c70f79207641a881c9e631bac1d28f309f4710042e9485b90b61ecc7d0c6e70e121a3c1a64f9f9daa213a7cec6eb072e3cc279fc6251e7d3cce2cf8f329f371ae432487069f3303940664f9787de17227cac2e309ba0f7401a4f93894a12323bbc84b0eed3e463a280649f1f217c3834f8d896e13d239ec73d0f313e2e31886789053191438345ff905217fa7c4c6510e393e1e32a82ac9f0b1b3438e4f838dca1aec38547378e6e21427c0c73d109e1bd27bfc24b0c393df6378824b075a197c392869d06d53dee065848e9ef30f8c2264f639ec61fb27bbc6f104960eb432f83630d3a1c923fdc85d0ff51c36373870c9eeb193438647c58de21f127b9c85110a61f0a7b8c6bd0e153dbe08181449edb191435e87069ed7147427a4f69897612f401a4f678de20ebc3924f65841a0ad27b1c84910c13d8621f843d00693d7e79b8f5d8dce1ae432487088b9b167c2e64f5b886e3d127acc3ad0e3d3b067608706904b17fc427885d1049200e2d08ee70b7d1ce639c88029eaf214c3fe4f55887610e401a4ed39da61ff27a9c03102f90f4605083d1021600d27a8c2b90cd53d3e79a88609e9b16942d380349e971aec2b787069e932144429882e9e8f3af44164f458c7e3c427a1c6451e831b9c3844f3f857219b279ec5a10c6a16fa79dc0cb04960eac1584f3984960ac279bcf2f10b53cd6424881a904f209c2ff4f3387de1732798c2d706991c1e37387069e5f21744274f2d8cb6084a795c65b1dcd3ca603287b10e8b20ac3a24f27878e1012792c043045607440fe40b3807e09dc0594f238ec205d6426877e82e705d400581729e43040407f86aa9e3f0b741b14f1d8d3a1aa42894f1b89f214043554f198082058404145cf8b46173c30e4f1783a207ea78ac057079a10dc2014f13845a08ac1424f118de2091430e4f0f8cb23c3621b861c9e0309047804f0580aa3c12785c055045e020a784c0fd02393c1e07e816102393c161098033080d3c0e2128473095d3c0632d82ae9dff09dc1674efd807e3bca77dc5a30dde1b2c3554ef984fa3baa77bc317067d3bd6184833e9de703f4186811c9de33bac777c63f05093bb61ac817a9dd700fc0594ee9909a1e2200ec05500393b9e1158ee68003003400081e10c520792773c05503a2084a00ec213003a020a3e8c84b0fa13b9637386bd07521c3a771c84f0e7a1ecc41d834d0bf21a52770c5e90bde1a541a68edf907e21243db4edd81f6048a76dc0770a693b6633084929daf1b2429685129dab21743d94ed38e6e217a768c2dd062d3b3e0de829903753b362d085bc8f8b0d9c30486fe8e771cec3e243df87be00d2765c1f71d8b16841f185c287031ac431583810de93b0e3738eca8f6b1b9c762873d109e3b0c3da873710be3b2e385870d0d0a179c37a4ec3869e1a247614ec990be3b1e42987b49d8b1b9c3d9885b069e1a3c3854ec386a217bc37a4ec18bfe217c413c853104d3afe3e08ebd90ba216a75dc73910c93ae603b807d059d) (ReplayFast.packedGroup 6 0x1bac1a845b78b3a16da088c039022117262cf85c883c700ec0f141e5807607920f0c03b03c10f6601e83d887af00f41eb40a7806e029a054c037015102ae01b80aa8267012c0994131809604c209ac04b026904be025812e816f012405b40bb809202ea05cc049017102f602480bc841301341044207809a081a08ac03902290f6e01e83da83cf00ec0f3420b809a082a089c03902250fce02783f287eb013c1fa43f1809e0fc21fbc04f07ed1c2e373870a8b97167c2e5479b90a61e6a408c85310251d1e42e87468f1b20ac3c6475190561d423f4c82b10411d6e415875a8fab20ac3f447cb90561f5200bc847002d1f1e42387ca8f2b211c3ca476f908e1dba3b1c8470ec51eb63e387ac8f4f1f1c3d347ef90221fba2ffc8350bfd205641a88328f4721243d1480f909220523dfc7bf101d20263df88088f9f1efc3e747f98f7e1fe23f5c7bf0fd51f663df87d8901b2034411479f901a1e7a3cbc80d0f2d1e3e406878e8e67213439947c9909a1f223bcc84d0ef11cc642587308f23212c3c84695908a1a5241dc8430d291d2642086948e8f20ec34a40658e9201923a0c74700c91cfe3a080648e6b1cfc03240178e6a005a399c733002d1ef63de87c710ce1c3a7f1c56d074e05a41a786930dce0d442fe868f0bea1c3c3fec85f10a61ff429e4f758dce3dd21a6c6eb06990d563758354869f1bac1a743538dd60d4a387c6e70e1d14f6374853c8b7316742dc45bb8b3a16ea3a6c0530e99173e37785ce9f3301447cc48d3894a234a42dc63110b516f637685bc9f131bbc7c44f858dde3e12796c0551e5902ce07480b29e4f015c7934f3b8cc23cea7b7c0531edd3d2e3268f4a9e3f1bc478f4f1784563c5a783c0411e0d3c260208f089dfb058477e4fcf81263be2109c0550425101e02b84068817015c205440580ae1012201c0570805102602b84088e431bbc390471f8dde1c7a391c6ef0e451c76377871c8e4b1bbc39241fb808607ea1b5c6f106d51bf637686fc83b7169c0ed43d38b4a0f4a091c0410245047e020811e823b010408e45d98b46176276ec0411db904fe029813e8283014c0a0414580a605120a1c0530285033602880cc82430104090413d80a604f2092c041024916fe2d085be8b8316842e045d78b46175a2eac5a30ba9174e2d185d283f3010c0fc4201808608020fec04303f907fe02181fe87cb01141f243638de20d8a1b2c6f106c90d9e378836686d31bc41b443818dca0e022e1c5a10b851bfe37686fe8df71bb437d46f98dda1be204ec0510139311e3728c46804b010c0124cb78c5a3b3212cc6331f9d095612c8255196d1cc639880169b8b37140c48d189a7334e40c48dde9fc3101c2d283cf0d553f7e355810d1f453f7630a8251049e1aac7edc4bf098200d27ebce810b323a127d1c6151f452c0e0aa803d16053e8e30980a31e993e0672783bf1c3d3aee32485ca8fc31b9c32684690e1e3aec3f0409d81ce11c404e4f2f8482039c0758e8d855e3b9c1434e698d321b6204ec09d0199313e0288055055d311e37486e7166d2c2e364865312d7168c7d14931877e39a2497c6c90db92476016843f125d23f62af8555161523ae34e88df8db21b6c0b2833e91a7194c464c437091d0096035802503f92306010802302f922ee4d581c71499216e32984a50cfd1ece372885a8e7b1cf43d948518d5a189c37ac6e50de91c262d18c468b9f1b14627428f9f9e195445986e5008a3b342de885111a622ec460892311ba08ec1cd89150d7a3cc43de87c710ce3d7438489790c9a168c36385d51d3624dc33c85d3051e11bc2e748c1916622ec42886270d5a230447e88c3873e0e6c48448c19f9e234c37286f5109e21743d980451d9a0e547af88c10b461b1c7ef48c191a63cbc46f8fd1124d22ee4598fcf10a20114766807100de01cc03a85bd11761b1462783b1118223240e3896a918322cc7e788510b7a22ec3628c4f0762234c37286270d5a226c37a884f10ba1ecc460886d1fa2071c46148c1838e2302469c37f06e6234a45dc6e5008a3b34498898311ce24741b986270d5a3e047e848519fba22cc0228ecd04963f6c7ac88bb11d6214445088fd073e21da47ec043008a3a346fb485180860b740208315065a0114766839511421b9431386ad0dea3d7c42888530f860f0415b8e9b114d23ae4598fdd1eb222ec1258fdb008a3b3447c86270d5a3f8436388fd1fae23aa7f0c07100e60cfc36d4f598d8a3d623cec8350f393f7603882e900e60cfc459837d1f9e0e4c7ee4fdf8caa175414a8e9a9fbb01040218df31ade0bc47274fdb807e010c1b6837f1fb20a2c4674fd98082010c7684f2f922a1ab47974fd7873e3d7a797c915122e189c7af4c478d8e311a74dc64f0cf5216e37a8f2f10b53a3674d85b11d191f7e41a87de9fab15943834f819f021eca7e9c8590e760f027afc6e51ebe1bd2581c4d11605205e10182ac8f4b077c314859d0d6a0dec169832f0b720bdc40b88350f493f4611d83711f393f3e01f8043058a3f3612082869f930b4c19783269dbf3b7c34a4c83842e3052580cb0100c931de149829906d531660328b010155313e328871e988f193c2ea481b903621243ee4c19906a205a3aac04910961d5405c4c078c9217223a1c8470e8601923c2c7eb039a1efc3c24bff80ca3f240f04b7182ba)) (q (ReplayFast.packedGroup 6 0x45362e886d8a29707440fc514981d23baa8a3c2e3049e0d8a8a2c63f0515450e07480ed08a1450625b853ca27f1af47a04f858e523e1289ec62f22771cb437c5139805e07f289bc64f0cf144d61be8850a26718bc1c286faa26312e4355512f875e173e39585cea25b14f439c88651e951a0e79b87068d031a0c3008680909b167c426512b8e4e3d92894c73721b9449e8078f491ea11d1e16986c30e8d177e11185dea24b05740a14fd58d763f52891c7370de9448631d86fe9e1f168c787511f9f4a219c7a0511d873e3d0288dc5db0c863d4288ccf410bea0d3212fc2b904bd445e36785d29ea318947a8434b8bf20d2c41e4f858ca23e123d3d0a105a61e9a855c645073642aa88ac3ef1e9615bc43187df08cd444e39386f8a2230ae41e0510f8736443611d834ca1ff0f8c65b50198d5243fc80c83689d9718fc765504fa09e218a885c30f09c9442616e8ed10622058408f41f783ee18e41424811902220ba844c28d051207ac1238034a09f205433550458d361b7a554c6b106ee1bd2553cf470e0d2a8e31c904495431bc48274a9f95422a9c54f854115452a9e29f854515512a865508aa70a862aaa09bc02f005204dc8445077880e100c78a9076a20f057436a91058282440e08381050d55440604880e31dd642b422bc4370cc23f2a124c2490422196c156444f88ae181c227478581c21e1425050ff85c6093c1b4478f8f1e1f3287ec2a71f9543ee2e38208a1f318e42df50f781c21e043f381cd0942061422c90ac9e1b0f9431b8f0ca1eb1e4410350f381b200dc02580f30ec143c6304861b08a51e7e017802b03051d06186812089231f643ba448b8916124215fc7410f3e0afa2f0c5991d69177e026803b039e177c10487910f0e1cd42f081e2a1df0f5c3e78752a1db03ac25750eb825e004410348c98cba2322874c69b09bd439e300860f08a53f2e31f90549d6f199c75b45df8076177c2ed8fcaa1cb020403c84aea1c71634721475581161d52870cf21023d437e20a8742a1bb188c358837d0de9436e303861b0509436631e86fea1af110c224861ca1ab088401d804b029a3e42869c15501e613b409950d189ae1aaa084c10901260d740c150cf8ec61d62866c1090d55432e0798112a19307540fe4307860e0472863c4db023d4316088800b014d430e2828140a183139c29a50bf81fa047a85ec0f50225202e3ad880aa17711cc2868402a173027c0be47678f1e1d9a85bc087017202a485ac6e30ead42ce08890790261256e4ad80a88177021c05d50b181f205c4098876f0ef542be0b887770e9542b604880e301993e8675e8ed51f4142ae375868b0bfe1ee44318fa08d171a2c34890a99e82429e764834ca14b08c40fe50a3846607ea850c2d3213f0cbc17b509d81960eca54bca9706fe2bca73dce830b2239ea84dc68f0699426607c812ea12f022c05c4d4d807200f401d8d4ca12b1074644509398f630442e38c8ea123133c089508f8f1e1d02846c741101a1792845c62b0d5e1bd23dfc7bf0ee942267ed8514908b1ae47ae8f4f1089421e34e86a90a29421608680349d83108c76041e1839e0782841c27303f542061b7837b13652a461bf837306fa2a4283fc6f105ba0da430a86aaa0fb058c092507b848a0d9a83ccb070ed941de32c861ca0eb02640be50738f460be2838c2231f2141be3a88764a0db0b541b7834ea0d70db45029069069e0e2416a89daa0d3281481289c2a0cf092c1b550658c7a0e1c37d5063820604fa194c32f05a60ca2830c63d0df525ae32c86cf12d5417e0ef86b50b7141761d4882aa0b717f41aa505984820a2282bc24105614156120861ca0a7197c1d68724a0a307dc18b504f85ba3f7478f504d86ba1aaa825cfdd06d141260488034a08f056c09e504583ee16fa821c25106cd41063a3884ea07f1d0c3ac4f6b89663daa81ec61b051140ee16b834ea073057c0a147a78f4e1a5281bc4b909bd40d61ee84dca0670b74189503186b205fa808c573202140be13f861ca05b2c1c39f502b83ee18e42e150298c6e0f92813c3850dfd40961b8823b06a1408e330861ca04309141b1501f85ba1aaa80ec2451e3d406e127901984a23da280bc0951dd540560f58284a0271b1c803501187423dd2807c62b06fe1bd2806c6b7107d3d8e7b184f4a0171b642e9851b07ce13ca804c02b05cd3cde79b86f4a00f196c2e9500583aa07e2801c3c70805400637a8f9f069d3ffe3e987c907b13ff6180811c9ff70f5c3e780649ff3109c36c4ff7907a217a7fac24b05693fce31a8ecc9fe3040c7f7c15d02793fb611a833e9fd71d043cb82069fd30ac4159824904253f9e0b0811c9fcb092c1b14fc19e420472498c9311c853ede0fb83109f671dac39a4f798c6e3de27d6c09901993e5e32f871d8d8a1c72370c51b0dc13e5631b83e31d993dc632e8f849ecb18ec37c4f2f8c6a1be277fc23104013bd6081813c9de7197438e47dd8fba3b863f684f28917183c2454ec1878e101a75dc7310e6931de1728f9498b300dc62c4c078dd63eca567c6e71d8124761618f2e90bb008448e45eb8bd63b82429c0e11f81213635f8f969097167c75d48498de231da423c04b159d21162cf8c06908700ec7d6484180763eda41ac15d067d20ce1248f6490571b9c7b8482382c23bca410c2331de9204e0748efe86a3) (ReplayFast.packedGroup 6 0x4c28d9c149239e46ca915c22f067d18b6316867aa453440c09f522782ca3c2a912c4270805488e0d69100a44303cc791521f89e20fc290ec0fb1a6d486e07d81408e4719743914ef181263bc290cc04f21bd485e00d8023010548560ea82e680330064010808285ff0bfc35552138822117425051fd835247f2862c6e3218943be009800b21de02a2908c42d08e613fc201520f8d921b1c203520d809e0f147fd520b82420c043555209878e3b0420192078cb21752902c30b1fcd42f60a890bca407042c0c1520186163c1a8ffc095012e18728fec50320c547ee216815f0a0614d28fcc743000e044a8a5c463032e02e2115c22b229547de22f80b8a3eb066c05b51f38336425a3b0c0390ec147c601c8155083a1d824ebca0113ae0ddc52a43f3878a171c1f950c781fa431a831c15f20c547be0718eea88e311c423e861ca3db103c1e283f107ae1f243e951eb8cba1c928f4c4370cc212228f3c57920a53e861cd823b1f413dc62bc8f70a3cb1af41cf832f1d7e3d028f1c38921b10a4e149829d0c3947860d49062a3bf13b4098426381ea0bc4088425d84ba17bc13148e5839a239429051dd82be140c09f51db8076053c025842120e147660a580f9030e235409751d781ea05542678b0d82262c3429051d5890a100a76dc07b1db5474e10b81cf03c9474625c852b09c1473e83c8112a39b12bc8e5c63108a93c8e0e68f230225472621184852005332e01e84191f21330e04580b6998333041dd83b71995330666083b5198503de31e80f70dfd471e8df83b7189147162c085a10b46293c4b88aaf1925470e2768bc8983b0ee41da8c1ca3830eec5ce40ab81b202aa8dfc3bb076a30da8dec1630dbd46ee04c8f4c92e325c452351a1a3422fac61a82f3173946e60698b869577171c55d51b785de054c08851b5829246ce079812e90032054400519d8b622fb2847d19d18e6105c6444c83a11e320c5fd51b185e607828d7c15902a22ea28d6c043007e0a2a8d5c3bb18ad46a606c91a78112029a8d2d1a5186a0ef460d51a587760efc60e50a58b42169c85251a382b603ec08f51a1a3422e7c1768b96a3430bbc1788beca11f088c10e8be683cf423c0f3519f807a00ec5f8519d883e106c6364bff839e2ffa8cdd19b0e7d2d9e06c80e116cd431658390c4a3372c1c08a5199807200f45d15197861a456a8cac04916f5464e8c98c2b043230528c9c227043a300243ac42710e946463b88130a31f03d4581518d829605445e2915717511fc609887f10a41462e34c86daa2af056c8ab417582ea07328adc5a10b4e456a8c4cbd3179a0bc45ca518788ee10128c2cc41077e30a28c1c14b02614606027804b178145fe1df8c20a2fb0efc5cd517b89a6273a8bcc029023945de0ae91758d321a942d185a50a2e14542398404a2e7168c2d38212a2e30efc612516f8b2e1654642516998ea1344648516788f642b243ac5a30b4a13fc203487390e621d404140f78c7a1be439680f6972301045c842f597f62eb41788c4281ef0bd407b504f82c2049268cc5a10b4645c451342f58c7a0e2437c8727209e0bd468c506b80ca1f3c1ed42f58dce18f437c838707120db42cd85a10b46071c0e585950b1a165c0e482f514b228144ed8a530d723e6c1cd82d50d6a218442f883f1d8e41ac29c8a4085eb1a9430a85a10c8a45bc8b3916d22d20e6c16a870d22e6218442f82b7077e089c3d18ec720da0d3411f917509ba137c6428447021e0a1c0ee82f4a2eb13142d185a50dae14c42958407188230dc61d81b5036e013c20a8bb916fe02dc07c87590ec61d0c089803b05e945a62d085a322d145ce322870d10c6217c40a8ec70cda17bc3108a0105aa0d328b7c645191e1b5c62183b7077e1c347a3866e9a3316542cb916b22de184c2d085a5191e322436b842d22c20f9468c516f8b42168c8b7853f22e328942ed8a22a2df16842d18a3f0bb628f28b6c5a10b46269c2ed89a4a2d7289c29f8a40a2d3280c2ed8a00a2cf16842d189db13b2176c4eb504f8b42168c52e89df14ae298432186b50bb6413c51591658a7e2912827c6210c261a942cb86691062203c2db83d509ba1b5c8b08d1984ee11524b6c85f1d8e0d3a07bc38707123464889872d01ee16842d1896d22c20adc5248a4713fe292c35c8649073618848278f40a2c7131c2db516198860efc615515f97d616c461c49719492176c52540f786da0cb436b896d191e27fc1cd80f692db25c44b68a4a92e31684523496d8b46176c52440f78dce166c2d085a31492291c4ea8a4b0d723d7416a86b50c42218c4308c190f4620fc2db82f901ee2c0a4b4c5a10b4625a44b685db12e145760b28083046a08cc1434ff98d323fe28adc23303f92abe3808553155d444e31e86f8a20f31141df8c2e9a670b1433d4d198c7a444c5274b9181fa024c7a64b8f81da12ba2e8c04b0ba233fa3a2c7450a411b863008609056117465c88b8f009e01346998d190dc2174436c86db0a0a441a8acc1d705cd430e792914b1e0b18e476646e1809a34640278d3317222e3c3708213005e075c2888f05028134de0af90c28dc3013c699808100fa1b8469b8505080e00c40a046e1809a346411786e0a2af03ec08e5155878e0f92288c50b0a221aaa8a9c77f160e0442782c07f00fa3c128a8c22f0425453e07d815b0281))) (q (q (ReplayFast.packedGroup 6 0x1b7a995cf9f201d3ca67948338a653015402b85d8a64f186c143511181be0afa7b9d00f1ee64442992c0b9264724040e6532181ea0442405c0f502a2202a98fc7e70f8e0f62888c37f222116de790812284c318a460c879d0b6e09841ea80a5089d16de31485b6a63b080c2e5531b8126060a98cc3e5089d4c5e014811ea62b03848e753138216060a95ec36f25794b0e16f92c28d97195c36585d4a6231d0c87b52c384864b0a987c6070c360a2a986c781039936c63e183c09a530dc44e24a75886e114a534ca7506e229a2678c3bb1a5236c40cb8cf09a53064c0c78d28a55f4abc6d3819719dd4c2e0b090bea613091416e838306d140761c1901ca60f12d42b584330a794c161d6824b06cd4c0e222844b0c39419e1d69066a603134c6b24811902219aa97fc6010c1e113297ec42b07c949de93b8368a5f71b1c2ea4f53805a3d4a97cc3ab1e3d4bde4ef837b138d4bd603287eb09414bce02b83ff0069498e1bd9262a5e303ac93652ef9e2e0ab4976c2b525b308c496c52eb8bb62d2272ec6210bb6446c408905e9b4b39946d284f11cb94ba6085817ca5cf014c02881c0a5cb03b416752e39e3a1d3428c52e185c600bc1b552df8c4a098296ec44f08a601147aa52db8dd212d441e52d981ca0b3a1efc6371d9a16fc0f783dea5af0e842b88f829ef719847bd52d5873e44fa969c24b07560daa469c4370c62234c8f78452a5a30e842b6870ca2130dc44db4ed185ba442407e8ed121460c4a884c2dd221207ec03e8233023e0c4a33fc6330cfd40561219014a59f057409f52cd8cb6175278fc24b1e3d0306060848aa59703ec09f503ba24a050c0ad8312a0030b5c0b484b71dbe40ea347c851109e3b5475e86ad0c4e40041a8868f0bea3d02964c6270d5a16e2963c63f08a94b1612582dd04224b0e0f581daa58318cc1228284a57f19141bd82b923c94af619783971c8d4aee1b986f5109e3b541cd86bd1f3a17d479b52ad8caa09041628633055a3c9414252a9909e17d4954522f848218cc30e510d8ada05a4386870b0bea17cc3468c06805f00ac017817c9e6f3cdc7a0437585aa0dd4886504b8de2412a63bc6a918ed488631192aca41b052c910452382aa148a905c40f241947d60b0920a9e4705447914fdd8de23f727f0c0571fc1447e35e911e88c703642314fa186e23e828e7c0f9239d15de0458576a22b163491750f3811647d2866c14b219904de0388136a08f052c879468b81f6411a2fdc64d22290d2e2fd834a8be317c434552b385ae4aca958c657256144fe322913ea53f057c94f528d82a64a32131c15304c547de06b91f6a297035c8a543f388360fca904c4232411477e0a791dea363085c8d8518d82b246328e3c32d238d4ae60a88112a16f034485b50fb843a43ea95bc56120b94a8e07492a2a543057c9505279870a49e2933c43b24cd431e0b190c6a3cf1b348f341e1842e07823a0c1610e812136325884ca177109485d40bb81a202ea841c2312105212e35c884a908f052442348238082208a409c235102547be04891ee8ba301242e8515588464552801c423200516f630285bc9e4f108c7934f1780863c5a95ac66101960ad288fc3a5223e3cc2959c23b074a0d32958c6cb0ba54abe0c781931a454a161709284a55b3cdc89f4b0d82aa2c32955c2c520b13e263628f88a5533b541a652a787121bea58dcaa316352c5e92f8b16a54b090415650a98bce17bc8544181846a0602951c23104e60b3a950c50702811ea641e87a9064d4a7e27e8140a4b30584870478fa4b20f921edc41b0b623bac12983db0f1e4a6a94ececd03f54a6e10e85b1039e078a94cc0e708f63eb60d68faca52f181c24752958cc21232848c0f502aa4242949c6330cf9002601e87c70e8600241eb529181d249b2947c6110c36124a946c2f102294a2629b9288a51706246615283a4be4a0a944c58d14754a1e0b190e08143028404f861ca50b0b7c01a446388c6065c85b52839486287c2a28a3aa503194c21b927f8c6218727c4c72b1f11407e378901ea4fb197c1d8871e8567109420242ab85661844155527b8c6a1bfa93ccf1f24ef182437f527590be3b1c81d5265a4ca1132939c1ed03b540a68148452a4e33d341e386ab05c600d2937c5a50b420f92936c0931dd5497e92f853f0a8228a2935c3a513d549a63118aa8a4cf02bc12380a2a4cb18fc775844ea4c7077c6f1526182e21ddc3af51b381e646ca92fca4d0a86288290fc417078a117490f50cb8292432a92ec403240e101a92dc08724b53b1631b8ec4a4b7034405452598c6e16fa92bc26d0c3949560e78206a4a748643a780a8a4a3106426683d6a49f008c00d8163085a020a0bac0d9011205d4054524d884e020a925c599039947de04591f6a473022401b80e10296012c91c5249a41e1aaa923c6d51e4148e691c873ea2cf06cc8b35245884a11dc20152439f221fdc29245238a46044a920c76d160e424291fc6c70ba5385e70b831f1c1948f62678760a4773e443c181cca4731b8c05452378da2440a91ac597039943360c381cc851b1314860428385061824146410b82164332919c49107e9148e3b487f90a45454e36382129017454c0e6458b885614d22bbc0d708c6162c29b80b9101615da918c089015148be0a88193244148b6366857923d5473e0a5818711aa) (ReplayFast.packedGroup 6 0x4a5e3009296a887165c2ca8eaea88314ac36c543f86160cfaa1ec65d086e124a7c9c65300ae014421b8f92a877109c69b85050062100a7e4c6bd073e3f22a1cc05300ae1462a1bc39f1eb94b8e34e92e2a64b021c9925435877a0ee4737524d80ae49329cfc43707ba4e2a8f0c15d23c10dd61cd8374a0b70b4c35b832f0f5134c60c48d3086ab159425b939f20b60d5442f85f50e1d4cc621b9330a8671e8c53d5431884a101aa17c6bb0ae21c3aa16c6890de93cce35f8f32a85712cc35d8694a8531ae4387500d896a4032a13c43f018e124a9e4c6252792097a412c59d0c4e209442854258d5a4aea853c39b0f671ecca128689214d50967a086850f6544fe1d2913ea233188c37a47bb90ca1eec16b86bd2231201639c8865100a3e94a11c39b2135093e171824f06d550868ff80b2a73b36cc0c78d2aa6173af43fd84b70aca4e747ea4f338c963cca828c6f70b7d3ede1c1930905ba41447db8ecb2615507e0498034a5531a4c346868706e63cde1cd90a91e6e4aa437a541d837a02640e0541ba7822822a0cc04300820c5254cc5531531505e1889259062d39ce2c88e8e9ad735ac2698e729ddf09141c18eee9f1719447c552ab8c664aaa30dc61b0899505671785b11bcd504e1b68850a6e30e7c9b8541187420e7c4cc540f87f61222a06c63f0899502e1cf882aa1371c3438585f5213550262b48f749dbf1b9c16b8edf1e611a3e1cd868ea80f191438654058bb621329e1c5db27854d9e35e93668b9b013c02685cca5c318c4970540387ce080c2e654018c9a15a4383530782ce4c1a9ffcf471e813dc63938f70a7fb109c20353fb8d921b7a7d4cfa90db54fe62958582a7ef1ab48074ef38afe1b143938ef2a7eb156c414c6bb10514fce16986b71079447635e911ca7e30db489053ef897214ac28a53ed8e4e3e5a9f5c6c50e492ffe10b8bfea1d71dbc3ca90eaa7d3021c05b53e784ee4a429f2c143027a1b2488153e38856011402880e503014f8627e86aaa7bf38fc6b084d11c5d4f761c390d894db0e745364e578772395a9edc0e9059d4f6611682b4a7af4d0456553d5886e129422650238496408a885cec507c6442a9e9c10f09c54f4658091a8a79f20543dc40038fe2000c3a253cd86e2271a9bcc0f30ec14cae9958fd0a6cb094c15f45eb896e17aa7f1cf3d045617521d3c3a71fc54cde3539378a5c31bc49b250f388364cda694c24f25c115de1b98d28833f067c2bb40d581aa43ca09bc069026d15be35d856e8b9b1ae42e653538c624d4a82ac6ed20a9417e314905ea53f041c94f527180ae49c23ffc6310cf517e60a8876086a71ffc402883f1f4a17e41a953cb892a114a31ac635268d4f2639e834ca78f032c76c53c58c8e126c33453c38c8619a2697c18f1a5d4ece04593b2a16703cc85953c186e6298a9dfc2c5055d4ef61629292a7770dbc4e753b9892a4a4a9dbc36f05ed4ed61b789dca0b73b1c7ab905a9a6718cc32a8d32a767066c85853b1893619b29d7c6450cd11fc60a787f086570134025832aa74f137426f83e1274d416e82d853ca75b3ba440f53ab8c1e11529d4c6eb047618942ff53918dda4e429d3c11b01054e961ea84e2a54f18f495353998cc24e629d1c66120ad443621087429fc73f8c764910ca743090432a82c505594e7e7d288670f761ce425b85650e1e4e762f9853ca73704b46c4539981960aba9cbc64d0ad21c3a2b7c64d0ade1c3a9b3c2d7074a4d9a9cac241055d4e4e36792cc84eb099413a861c9e6f42a479b53918cc2415288bc65b222d4e3e0828144a44319149105075835a41d29c6c2351e314e2e1fd83d2961f19143268b0ea713014c02881b8a0e741cc42a53878476447a9c2d10302894e0e0ae814083ef09040fb4ed39da63f52550c38515414e063228fd4a6ff02840c147218e3e1c8432e85829dc33b84430537d85aa1a529bdc633050d173632485cca1170de4845504185aa410455453798b423c5c188537793fe1efe1b98a4c8aeb1efc2ba53758d9a1aaa9b9cfa10f311ca631787290df14dc63269360a6df0c0c35548279d8e1a44413536d8086010418b52cb82b64b2a9b5c39f13d52aae9b589bc95072a0c55b837d15e52a5e5558a96a6b74d6c526536b86fe29329b4c653094a19f234ac6e70d294d9e85492baa6af1bac76393569dc712947719354962719143118f3696130b4437f836d069929ee3db8a7a8d2b17c434a883f1f4a29ee43091188be317e42f8457394f62c4c2b9856d16112c4e599856b16252a0e1b9836f158529ee5458a830ad229ea9b2c6551efd4d8e7428e7509a235ba9b0c62b06fe3cda917c655245d4d7e262928295570dcc1b88aaaa6bb0dbc4ea535b86fa27529acc4b326b14cfe99f836aa6b317ac4f548d3894a234a9abc69110794d5631884a514e94d4e252843708a138d62cb8e34a6a306e438c81ba9f673ecc098534f876247ae2bf91eaa69b0284989534b86e226f29a4c3ad1fc9415631e80f720a94d0e366865f0afa4d0a9a3c0450086170a9a2c65f26870ec4392534186fa277a771d1ef091917ae1b986e5072e0b5c36185eb1dc61bd299fc24507251a462fc869106994cf6398874aa67705a4522533984224b321b3c36b06ce0b741c953378b620f6299ac41f24754cce20f8742a6631984247532f84960eac1b3532d8d3a)) (q (ReplayFast.packedGroup 6 0x11445f9872f051e0cb430586a50c2a16843018977046a0cec33e8c23088e137c1438b65021e095c5588a93152a1ab41be82d320e645da4bbc4c50e5e25943528977157e12b47e34abf8cc6214c63c497787c20a3a4b2c9770a8225924a5c94b1931114634c86a7051e2afc215869f0b4651742958fe108a2138464c8c171902171c52e4abf9cd2114611986d70b4e16840fd919701ee1a9426f898c851f0a3c2288aa58612456a228c45128dd247620d842118dd1146147891d08a225260b0943e923b25242709473123a17942e38a818b46297248ec60b0c06247411a867d0cf6020414785a30b4a1b5c22884070616455c8ba44e18b46169c8a8445188a2528c35284510dae13844c6ca2b14c615145274981880a31aa2f2cc6b0b622fca228c28f0c062474305867b28aa19e407682350d3226042d08e6902ca261c7dd428f8d320a3c36c8949123a198c30a86a70b42180c396845102c2465c4c6833f042a08d41178f07050a0da4a4e946718962fb42f286b10b622b84558932b15f526362289197123a1cb44a486630b46169c174833b0426320c2f28a630c2a180c1bf89c705164efca4945e598962fb4602841b0b62474c9d685e488a32474396828f12921a9435385a109c2114418b898d29362a042688bf117460bcc9eb44d18b621342540cb4506fa2b12268cbf709a22e5a4c6c5a116462c7c55f837d233a312a228c91d0c26168430185a7131a19dc8418450931b24742d385a1046607ec8ad833d0086182c30a86030cfa0a2407588bf0956020a147c91d0c16180c36b828f085a19e2147c1651292247430586030b46169c2d286d70cf219ec37d823501da084c90b8019051e00d4926898d1297305c2e38c809293326436b8c73007a247435286a70b42168c2d38c8f0832252c10994a512923054036807500fe0cfc590943f06122eb42708bfb02aa134458f8ad5163a2c8c2da81c715022d04552932b15d63b46a4f92d296830c245fd82e9009a094c1628bff01be30aa590c94b129201fc19f806d294a323c6398b211da22d04186946a9683315c30a86a70c063bdca49828a9643315c4a5894900fe01b4a5286150d4e16842d381fb17f63bdc4e3825b29222db24a5c2351856252c1de8c56929708bc11a8c2b04662fec6398c8f0c1618544a58b4116862eb42688aa504ae517a4a5c91d191e31cc35284dd12962d0c5d6494b84a608bc60a804d046a30ac10a8419007a198c0aa9110929331cc6478419007a247433185a30b4e084c60a804d294a252c1298ed1277e4a4c1b68b21067e50fc1748309175a2fec0aa84d117fe252406780829643013420c803d065a16842d1814702c205745d68bc909a22c7c5908ad51646081419191111fa54a4e2d185a704264efc949816128d72eb42688a2aa5274a4c19f53bf8c16185402893bea527180c30a91ad0c16020c166929328fa0a12768d4a50d4a1854353860309c20584a1f833f18ae0c34a0d88bf05162e441b4494ba94a1a944a58161287e0cfc26e8c572836185435385a10b4e3b424a5c5a70b4207ec5fd8c8f18e624743528bad09c2134458f894b12922a940ef8abf067a020c164946aa94b3264a51c72d1239528634c88de923b169c2d0891d046607ec07b92eb8e5e32648c7d46114c1461e2d085a325d5413e5f1918f17593fe611a92e4923b2984a30891c9ef71b5c26e491d923a31cc7bd8bfb0d4a16845158ff90e5e03dca3484e30616277a7fcc91d22421cba7bdcbfb0c2a1a9c2d085a7098a3dec62b872f01ee51a49e689df14123b4676883689ef713145a18bad09a21b5c6474b438616413a5a0c6a509b9261e64c8c750b622ff248ec91d0b46169c11a82130c2616842d28c9918ea2ff460b85b11cd22d0459d85c7038e32045478ff9130e101443a8f7a923b1a6430586150b42180c2d185a5193231d45fe8c2f0b62260c5a18b410cce0ae47348c8b156205944c0891d1e16305c15785c7230e3202a4fc17702f23d32a4ec36d1522519aa4dcc53189613445cf549982ba485c7f7549781d2525600c8eeaa8a716842d39452a8d7182c301867d185616842d3807901d607eca3554938c2a1a9ca48cb9106d2506a8b4d169175d523e0fd8309051152365e883bf17a5522e5d89489831e2ddaa43cbcd17a2095c5aa54678b422ad45658aff06e2519c5f6548598362fac12b8b5ca9072fbc61b82f1174152065bf83bb170151fe60185c7187551f602186150c060a240f880eb010551ee1438390a8f32fa42d88c20a8ef165c63c54758b4616942828406a8e72f9c2d88c0aa8e3136ca2e51778d5a1854301900f10a20db41be82851525261e2d08987130603b411a86990d4e1a7c2d184251f7606048bb8fe0a8df168452b546d88a603a40c04fd39fa62142975d2eb168951ae5fd825716d951a64e381df14ad519e5a281df1569518e2d085a328c551960d991dca8c72b142ed8ac6a8c316842d18a5d0bb6295a58ac6430c8e2c52a2fcb6d23de0aba559c6130c06168c310844d092a19a4338864305722acaa2ec42b24dd516e3338c2ea8b31cbc36d545781f63e8aa2ac5a10b4e09c4a29c23103f54f465b18bd901b205449e8545180164ae2a27c0f7071d46ee08191baa89b30dc1df8c1ea89710b42575449838e26b27dcc42d1f71511e52294458a7e293a99fd33f06c9) (ReplayFast.packedGroup 6 0xa3c353831506220d8c0f383950c16185415682b500a22b1a473c39d072e29da1b1c0f713ea079c1ca828f0d4e16842d18ae706c6239ca0c838514062bec54e839d14ee2ab44749455158923a630a85a311d2204495a8c4328fe3c9c8af48e98c16185457082b091cf2b9c4fa81e7051e1a9c4738905157216bc53648e78b4e03dc2d081ff15ce2c8430a86a703ce0e541b589f5051e0e744c1899311d229ac473949e930716844c185af151d2c864fa828f0b422bec4c98a9c86c727d40f38395051e185435385a10b4e0d8c57d8a9d164207fc4c98ab89643182c30a86a7266e0c44a2982ac963f310c18e8c1495cf079c565c39713e92b1e559884907212ab61db81e6930b0edc60d4973a2fa2e720f3c9f503ce25ca483c315072520462d185a7045a084a2d7caad00aa2b9a0f3c81103ce16bc14786a70b46169c39782c704262b1c4c2832f120e2b2a4c2c5af051e261461b4ac7851e1a9ca0c8ac715cf182c30a83ab1f7a2ab22d7c5af03ce2044573872e963b1ab49954ae7858a0e420f3c28f03ce4582570d1ef29092b2e4828aad158d2b2681f8cc2955b1a9c76841e783ce2b244c2c3ab158d079e2d78811155a1a9c1478905071e2b14573898503ce0cd461b8acb07652616147869915c2467a0f3c6a7051e24141c78ae7158a25cc34c85a103ce306c11486df28e251e4610841b0e5e2614331908d03962cea570d4710dbd2416a0c890283cf0efc06f8227051e079c5ce8ae11872106c5738905071a518c9b24ae7851e1a9c562831495c31a6436f86a70d3e168c215945d098a14ac7f08c3b022a013c20a902c83cf1a6414786df28e20a3c61c841b0b420e3c1c88ac504a62fac8af898503cd2b2e147861302b2052c0a88c3f17722e7407d81b5036234dc6208b7f278e30ec2328a1a95930a3ca264ac58c2a182c62786a50d4e168c2d385a51dce0c3c15782ad076603140d881ab21092ab617488110b5e2ab45628ac7a892293a556caad02ce0ba440885af0c2a1a9c1b5838e958b0eac1c74aad85d218543058c4f051e168c2d38aad22ae2b14157821300fa3c241978bd2958b2acc5eb82a515cd2ace02085a70b4a026407e8034955b0ba440885af0c1618542d18aad1dce0ab4147838f06b25232556c2e9102216bc147948323122a061ac838e92cb4cec4d648118b5e20445408aad01ee271c8c7896514c12ab61c280f7051e1a6435385a128aa0c5436f9471138e463c5308a0914ae2acc9e78fd09527180c37c4a818c0644ea4b9c28f231520462d080f7051e169c0ff87a517d6204407b85a128d120463d2828f10221cb462248118b420a3c56285a3158e2b242ed8c428f4b0cbc4ef45af9502204462485af0f4a2c7430186fb01ee0a3c35385a112e62b84188497395722a4c5628fd10e5a1ee4564881522351e963018811189216bc37d80f7051e25cc3d245af851e30d42d7832f051e277c4b9c6a70c2a0da461a89730b4650641888313293e3b9c55645af963a16bc5dd828f186a25cc2d083b3030a069c0d88bd5234a5204045829501a6301405b87590f162c7c5628acb157242943568bed2656078258fc6a70b42169ca0c83110626420ca2b45af963a0a3c61a86150d4e168430185a30b4e0c8460282131dce3c4c1888bed18ae2a4c5628acb157216bc9954b1d851e0cbc61a497380a601544b9481190222c7407b92f6963b4d045314aeb976a2f242e38bc095cf2f3c5d8832117a5204645f86a715021854408836915ce1bcca0d4ae78d4e1854540881106d20a3c1888ae715fe03dc570d453234920464088ae095cf4f3407b93c095c30a3c3539419062603f47a680990b460c44773860b0c2a0abca2980f714c5204614786a728320c4c07e8f4d01322e442d183111dce077430586150b420dfc52b89c7055e189c95582b714c2463c321881125912ab6345897293270cbc0ef8bea92e72eec1908c048cf301fc040833e88a32eac5b59047178d0a3e1478451084619e2228c45101ee0a3c27086990b42168c33c807b010210a421586d90e5a0b3c52e8a952126166459d8aad167a176c4b2c2b9185519e622880f71eca19e43d2c72d13ea16848c789c713be1e9452b4679851e49bc22891211eca1a9418586d709bd114614784e10b4619e44c98b49167e25cc4b284510852108c8498599152b2a5463c4ab588b23c9a228c5a10b4a0a3c9378679132625cc4b28ae70b462d245a28451008a138430586a50c2a180c26f81611cd22b8433e8447094a12b4143840501062ad419d8acb03be1e945f385c717e52b8633b8ad492cb0114215896492e72d2c39791871931259630586130c062b84a36867c8cf3182c301897312ca2bac36b867895d70a3c4b9842b28ba138434c86a70d3e168c3978c990a563f844a59461168d259614789730856259402292eb15c3182c30184ad03021b5c33d49739cd22594147860b0b42180c2d1872f12e6108c7939155094a19f456ac2350c261a94301845309be03a478c4abf957e108420f8c84957f4254647497392e62a02558c4150826323a4bbc6130c06114a4b9c72f08a20a3c270909312ee104c4b98a950cee111c0ac804f19062afc2e38b6d17f62ac46154abf97ce30045ac8ab181be095c62c49738826013c33184e108a2320c0ac859901c225cc7df4a959912171c6074977931a)))) (q (q (q (ReplayFast.packedGroup 6 0x28f42d18a3f0c2a1a9c2d385a50a9602bc01a80fb02322efc4e9818713420df4625885111d2213c1b583af1d7a3e6c0f3454b96c600445d1889717222f648f78b83031226844dd8a4316c600445d1889717221a9c1bf8c4b25a60e4200cc94f00222e8c30186f301ee1bfc2ca859718de31b443a8163085a31ac53b8b6323de03ac5c18eeb01a600a400c8893023e481410a84c51872152c0ab8807243231ca4a7cc71129e4a245ec494f8c261a94638801117461a6430580fd126629dc5b18b910126014c02b88c12872060c5df84931ece2a3c2a9894e9517184c301845494ef184c3018a6b814a11524c0c58d02960732499c051156524162d185a5286121062d385a5007e507a0aac75f11de02f6069928a802b15144ea4011802230e41db83bf18be308414a80bc80230054371898d02aa308406f8a6b02a226047748b0707720ef462f8c4b06b224149368fcf04a603dc5f8838f05d221040088110920b26040aa8c21077a312c1dc8c5f06b2037c0a88015160e1b8c30a860316c6241405390c500160ba44998287071529b6113921894d703ac0738b631706241404380a682ab260400a8b070b42169c0aa8b63007e024c84193e717e2312c1798151022203c40798f4d00a62efa0aac98d002a1b8c06c81551706021c53580a682ab05544c08015160e014404c8151022203c40798f4d177e01c40d2813c82ab036400a86e314ee029c0058a6d05d2456c5f88c7304462a2c637891d02aa48f253bc98d14d7094c535498197b226045b1898d002a1b8c8d48253120a3084535c23501da0b3c33b8c7493032f6407a8a8b002a2c1c0a8811105d2456c5f8898114ee088c6394981931a168c2d2840d00c231cc5358415177e26046358771080a1d6c22c847723e62e0a545c04d151529de4c68bd901ea0054583815102220ba48ad8bf105e6312c53b8c21046a204c33b94a094ef05445ec803901be1d0c3ac8a7725162e0a545c4e1181529de01c815101be1d0c3c08bd9007e263408786a50d4e169c2d28051012200d4086916718e206340e6858f18de29b636b8c74931b184c301844c920b16842d3825304ae428c5f8413381ea241205dc2f3022100562708c0b01762efc0a48a9d007201343b689810e7e0384636876d017626045df8c0b0f261f4c099842d084a31bc6358c7309da43ec2e3801507e904ce60580bb177e052454e8039009a1db44c0873f01e61a64353869f0b4604cc63791751fc231ac869898d23bd04ce60580bb177e052454e8039009a1db44c0873f021e1a940b2813309ce138c29a413381e605244238133131b0c8c62f898d01be30824c0cbbf0b461694206908f18e610546358405080e11cc23b84e718e22e0c0d18846817729b462f8aad184202ec5b1898114ed02ee3ab8a6d18be2ab461080bb081a302c0268793007216842d3908317e2073c10b820918e6171c6358427084a31bc636815501c21cfa4c0c75714da317c5568c21017610340ae8c0b009a00e406893e9030a050c2968c6f02aa2ae205dc0bb046a05740299499010606140d8803f17062d8c54593e88177168c2d2807b01ca03b40748b8318da2d8c05d845908be2602556c0df181600e46398a6b02a21eba536cc0b14da308410c804d007231cc535815101be1cfa536c3951816013401c86990c16185411a8aad03ce1c7c3928a6d18e61b5c10e872b18de055439f80cf01c20b3c6368253056a4a648b393d0955b2ab463a4ab9953a1cfa556c235072a0574605804d0f2600e42d18a6d18e60cfc36b821d18de055439f80cf01c231b433b8ff9155a407463585c704160e945014aad8c2a168c2d28425242e101495a813c953b08746394a8f89ce168c2d284eb09e231bc9fe8c6a931b063c53b47af809a087439f431d902202f66058157131a0c7405e821b009a16842d387af210642945b182e9006e3ca23d7c04d17e2467c0e78fea863b02f43d780410436013430986150b42169c190831d177e317c02980fb0d163d340c281b1034e028c5c18bd92106055c5458cc3233e40fa05ec21b18ea29b45df832114da2efc0318061081a31cc847841501da19dc63584af1e06116423b8c711706068c05e90eb0eb12a2e0698a7785322e0a3d7c32d13261ebc1908bbf17462fc40e781532332086c0268699131a29b439a8791041231cc2e38c6b14ee109c36f4a778b461694203947509ce14346378c710b1e490a536cc7314d7103448e841528ea31aa4c9c6a728aa0c4c85247af9746054c10d8bf1039e0bc410387910f5e0ce24c6c0df18420eec06980d918962e0c5b18983812202ca499d19722b62e8c174890582a20442481c21b0642081a474d44f0715239e06980df16f9190e8df91c718690d8e0c3818916e90a3e5db80fb1735079e4fa81e7051e0e74a248a8a851f079c4fa88e70c860d8c147839715722bfc1be832f071e30d2473c1850c8627d414785af130601140218903065e457c621464386c6079c1ca860b0c2a168c3218ee7055a514c16292ea8c870a3c353941906c627d40f383950c1618542d385a506220c541b688e9203a0e5c47389330c860ac4062803502322632321c5a115f60d8c57f86ad0c4e168c50182b7058a2bf42ed86430cd63d2488c48e9851e1a9c18a831106c6079c1ca860b0c2a23a402a881105622acc1b5839091d3) (ReplayFast.packedGroup 6 0x310a59dc011022e51c4074842b008a2e7c59d80530302470259dc011022e51c45cf8b932382052c008811728e2111c5d3859701d210ac02293e303022dcc02b818f174a104459d4b238c2a168430185a717d2523c8ad4abf991e088c5fb4a95830a3fba4a7c73f0dc648c2452c185224921060728fac8fe313845a5474581ea1d8218ec089006e494a145c3bf16b9045e14588410b46169c08b807901ce2afc1098a94822f1a644a7831d05161a940088841085249bc26f84c5022e1a642d1874516da2d6c54a842100a202d456286df0fe23c6419d91568e8b464c08b8ba3051605642d08011108210a4352926f09be131402285a30b4e00dc59191751d822ac45a5873f18b21b8c12980a924b6021404487451e9a046407e81ff290d1d162d085a700d601440fd8b46863b0a2c08b85a10b4620445a4805300ae0c7445588a511222bac57e84ed0bba1d145b24b498d4a0044420842924de137c34c938d0dbd1d16408828b02b2004442084290d4a49bc26f84c5022e168c01b80d9164645d47608ab116961cfc62c86e304a602a492d945301122d1c4998be30b2a1d12591c0d902b2004402280fb02b629ac09e8085030a02a4371877f15ab16540e64abf8b42168c07684ad185616544b848ad8b42168c2528970914716842d1804f0092228c4548b85171a176c79384a511592a5630a860b056e0aba145c6a500222104214926f09be045c5b480d915aa1b8c54a8037191e2afc558909318220a2c3d74ad58152496c0448b8912662f7a145cb690c2a180c2d1918d16920c2c8cb828b18a62fdc12d89c0957f210408b8b69152a2ac46478c7b009e036401b801108521a9493784df008a015456a8b8901ce24cc14b8bdf184e022411380a916fa1d3c8ab8abf274d2b5606c80370b46169c92d874f04262afe10a822f1692486254ac0110b463c9c562847308b22e246468197216d21064bb81178022111c08b80e101be2d04612844723de03dc02882970b42168c4209155152a2bfa420c4470d320f8456a86de822f0044223916f0d4a16842d18abf022e137c937915500da2c8c6478c8918fe2eb42678a2510822bf41f78a7709422f8c3f38763217921062678b0d23ae03c44208be296470044352811709be111c8b78b2295ff296c57f8a249647168430185a3250644ec4b84aff8a8628fa3fac1b30285149e0c48b22822f045c00884470a4e42fc53b8b91098a0c7402b80550b42168c45588a51122424c54a8afd0bb6214a293c1170022111c55f916f153a465c5c1918d024a455c26285270e8a2f8a293c011088e2afc57f8bd50fea149c5e28bf7009600ec111874297ab1e040e6818706c643dc5e147458b462f7c5e68bb10076088c025874509ce13b47608bda9707180c54e830b0dfe0ba48cb86a50022111c55f916f008a182c5eb867d046a03a45ea8bd91706014c9d391a297b3182c3018011088e19f407482350d4e185418583690dfe0ba48cb8b4517d62f640288f1907c24a0a5eccb7916f62f645c04beb846a45ca5eac2350d4e18541b485a30b4e2f7c5e68bd502b22f641098bce97b300ec5ec4bd78d4e185454e830b06d2180c37f82e9232e00442238abf0b46169c5eb8bdf179a2f540ac803b0676084c5e78bd9809a2ffc1bf8371140d2f5e008844722de16842d1897115fd29ae0298a6a95ff004422380450b4e16946478aff02b2014c07d8b45006a02445c64aff8022168c5e48aff239e139c760411780220114352807f00fa01a403b926f274e137c08b8fe715392f4e8b88c3c977f06248fb47f1969e2da45a98b65126616542768b55030e1fc25d1c0df01b22d6a5becb8316fa1cfc37180a90b2a2da2558cab118f6108463f4b8382b2052c5e24b7d9f221cfc3c186e3039a02a45a9818716a92d1e5a39181171a2e245bc8b4f16ea2e1421081590b2a088c06c8b6389da1d125a5c04f009a30325a4c15902ae30fa5a3c03b006e2d5a5a2c18926464a2a5a0c0e123712cf639f8c830c860a548d24b3b96e62e945d38b2388be1e12590c03900762e5a57fcbe319122f2498a8afd991e470c63f4afb979210545e047f181f21fc2573c6a509bd2b861cd8a02958f516c64c4ac588ee3c9a55cc1810db52ace1d281e6955f05248594aad88b2157c2b94a9d8d321b7a3f1c14926f11d5631386ad1ebd035e06b80b50c16184c2d18f271d82116424784a10a1a1f8c1b18754951f3264a2d8c8a9317262c5574a7780a6040c420494f89c21b7a053d0b5014d152e09887750ff2149218ec6990d4a014c02b851680330144824401198ea0c7400c894f0c26180c2a5872714ee21d492f8c6b08aa14ac008454b98ea0c7400c85a10b461504393872b14aa296c2a58a5e8023263418e894f00222e8c2d18a49113e28bc5c883ef17b228442bf847b25960d8c4d14a778d4a137492f4a6b81f63d32474d3171dd50c7663a831d0e5a00644a786130d4a180c92f84dd0a561b5c2c0845518721a9492f84dd129e21d4309860311d229ac2268677234929ae13b917e91d3182c3098ee2863b31d439785a10b4631cc4b888e9184229ac18e8c3894d703dc36b8ff918de166463648e980222e8c35283bd077e312c61c8f7b1685224e07d94648a97176c63940199476184c3018a6b129e0064941854f1486225c0088ba300822d8c5c88bd90b42)) (q (ReplayFast.packedGroup 6 0x3b40058bad08a22e9418e8229043a2e749138b98863b002c008811728e20c745ce815701ae2d4406c8037175a48643a783b724b62e8414c8b72863b035c008811728e2002c5a880d9006e10ac301861308a62eb4076804527c606045b98053008e015c92d8b93174a1d3c0a590de80170c7400881170c0651c430980d708a61a9c2d1800b01b2034c5b68b4f158a0a5c9f18b6516b2264c18a8b5d0b8e2d5c1788ac08017054400881170856180ca38861301ae114c076945d098a0114005874f0ec6045486582e9214a117c17a8bc900a6060222fc011022e5174262800b0e9e1d8c2288151022a0ba485280390c06184c06b845308be151c33b8c8117fa088c90c45478c06004408b861301ae114c076842b095d117e18e86030c26035c456845288a3004408b945d0b4614ac760400b863a180c008861301ae114c2d1854708be002c5b288ad1e4d002e2a3845f08a2054400881170856180c30980d708a6517426280450f5e496c0548085000a002c3b0875d222a1da402994751e9a040c5ed47698b462bec5628b748ebb045c00885a30ed22b143ae8bda8ed32e1443a8b8a8ebb168c562929918f9151e00881170c06184c06b845328ba13140228b6d0f5e496c5f18b8d00a24a648dd8527992644545e4445f809e054401c86030022045c30980d708a603b4a2e84c50856011420a84510fc61cfc3b08b070016045405482e916a642940298b5703024a345ae44518c06004408b861301ae114c076842b008a08a4111821d08a22d749138b5888a3496c055825328a6320c14b8b78863b004408b860328e2184c06b845328ba131402285a30b1a151c0288ac5052e4f8c4c98c83063a4a648dd8c9318fa1054228431d8022045c215860328e2184c06b84530a8e0a5c9f189931906168c5628b4b0b1a117c0a880ed0a4e19dc257847b19262f845b58c7d01b20c72293c1510022045c06b945d098a32645b78be519020364293454788be035c008811728ba13143b488750eba151c5a78b770f5f036485e906f2461151e0088603022e184c06b84530856228c22f815101da5174262804501a6151c029815f1f46020c078821502261d843b2875124b62db420a8b648ed3163422f86030022045c30980d708a603b4a2e84c50856182c5c58c9516d619dc92d84af0e9e124c3b1947521962f1a3aec45f0022045c21586030c26035c22980ed28ba1314022887523fa151c5a78b8d170a2dd420a9047045208745bf922716f5151e22f8011022e10ac301861301ae114c076945d098a034c2a3875d24b642dc3a784590ec612bc865867717951d768c08b6d16ca2d4c20a87e3043a20445ac454781a6054401c80d7031e06545a98afb17922ef492d82950dc61ebc5da445f8c06004408b94710c26035c22980ed08562d442c68bab175e19dc257845908f62dcc85b818f03122e4c8fe8b9481af004408b9471088e035c22f8597174d117e06b85970022111c22f8b4102a2035c47893e70b4e1684841811728ba13145fa8b8717ba16340248c8710ea51dc64482230a4f10543a2445f82a2035c47893e701d20044223811728ba13142159471008a1a94353805101220a5c7a680f1021a057ca3a8083169651dc10a845f0ec2104420a8c8888bf072c06bc8f127ce0044223811728e2517426280450d4a1a9c06b80e116822e9c5ee8051012242f47a68769021a20240af85470a6e321c28187f481af23c49f38011088e045ca388527174e2e5455d8b7303122ad43ae88ef0fd61df40e680630942035c22f8ba4956b0624008811728e2168c5df9097156a2e9255dc5a70b42420c008811728e2149c5cb8447174e23c49f38b210856011435286a700a2024414b93e31e9a2e645ce810d009a085c0ab9475174a1044988452791e24f9c0748011088e045ca2e84c5085651c4022860b0c261a94353852700a202447a680f1021a3c8c0af9475030a033424485030285149e47893e701d2169c2d090830022111c08b945d098a10ac022852703022cec59e8b491762169c2d090830022045ca3880e9008a10ac0c088f127ce46242238bdd0d4e0c5430586130b46057ca3a8083091a08b45e78bdb17c6117c55d4b4981ea06247914b3d82a2004408b945d098a10ac5bf8b77170e2de45ba822128ea2e1402784110e892cee008811728ba13140938b3a8a4f0544008811728ba131402980571706149c59dc0f31e460d8ca44452797822dd45d884110a4d23c607485a70b42420c0088447022e10aca3880450c16184c353831716762cf49f181811682014c02a8057091a2d245c18b8117822dd45d98bbb08be0bcc4784b818022045ca2e84c501e6432c79187650ed2063c3c6880916f22dec5c091b106fe15325c1cb410022045ca2e84c5170e2f0c0c7920c9693184c3058057091a014c0a88011022e51c435383170b4651dc2cb8bf518a22e1c5e182f3031e42cc47f83ef11e12cf659e859716912df62088f9096932cec0a885a70b42420c008811728e24684a2e84c5022a2cf40e587651642111c61e8bf50b1a0884643887510222d2c63c8c89168f10547c84b3d8022111c59e80e1168d2cf6008811728ba131459d81510b4e16848419471234204545838763088e190c14a8b3d168f30f41dd8c50967b2d1c008811728e22c8420f87af167a43dc8ca4b47a356) (ReplayFast.packedGroup 6 0x31546028c4d01af2c142e38b34801b017402f85a102221d7c3b287770f1a474c0f28bcf182600345828170811f004404882990166014401f8f4d01e20a5c2d385a12106017402f8bc9182a2fec6348a6b175a326433b820b02221d7c3b287910f1a49540f08b1f04a63fe2000c0b300a200fc0488f4d01e2004414b85a70b42420c02c805d00c2017c005803d0d32182c2cd845908f611dc06b816d18fe2f2460a8be317f62d341e28a6b053206340e78bad0e4a31a40f387030e0a326433b820b02221d7c3b287d10eee1cc43c683f1011e023400091d309de15942ff85b502e60d1c3a4420b975a169c2d0908317f60bcc17a881318ad05b62d380110b42420c0488051007e3d3407880b308b211ec23b80d7041606340b6420b852e002c5e78bcd17b60fcc0e787d70f2e43ea0b6c5a700221684841809100a200fc7a680f10166116423d847701ae1a9c34c829700be002c1ea860b0c2a168c14c872506d6032c0f3816d28e616c42f283f317de171c3eb8a030f2e0e94105416d8b422a142aa8a86822f002c01e85a10b46073c2d8873302da2cd206bc6a700220a5c02c800b007a18542d085a318262fe45f08bc718fa324c0e780d7078a16c42e383f3151a2cd43e981b10e660dac0b68af681af062c14c8c66816702cc0c28187032642b423d8be0816700440488051007e3d3435286a7024e043414c80b301e2004414b805100ba033c8c1812f09ce241406b83230642318461b91df046a05847dc8c6481af03c46048c0d063e477c6018c11046a493a059c011053202440598051052e169c2d0908300be1dcc3cb80d7022e30241da8c04822f169c2d09083007e017c067832306422fbc61b81cf046a0584104808318d210942e38c6081af1e5c06b83b517de495460440d7980a49545f6401181be239c5d180e1184a004408b8051007e02447a680f100ba002c06b84d317362e445e8828b08b211ec23b8c291846163429b84f10aea04c2145c0df01c2309400580d7099a309c21684d317362e8c47380511722004430586150b4616948568405051630a40db8c1f055a13844c2428b98461a945e881270d32153c2c6853709e2146459240d781be2e8c473805101c2309401f80911e9a002c1ea86a501ae138c26e8b9102322f448f7828b251230a2145c42d007e033c2d0847b215a12bc0db85af289e4ab208bc185032642b423d8c2881af037c4738ba301c2309400881cb038a29fc028803f01223d3406b8c1f035606dc5e88c290a6e287a06bc3b7183a306c06b8b431735035e09386a50d4e043c8d9810d072e05dc4fc401180a200fc0488f4d00160f54352828f176e043c53b916717a230a40c68011217a1d7c3bb84e30a6e29f40b981b115a60e5c60f401180a200fc0488f4d051e134c005c0110016035c5d184470639035e008811728e2117c14580d702a2002ca2e84c50b42169c2c684510e8a08543a885470e9e1d8c08a82e903fa320c27082f48ea30854113822904462c8c60d445188be035c008811728ba131422887af16d621d45b244518022045c22f84510eda180c309845301ae517426285a30eba1da407990cb031e1d948c1875109ce496c7608b648ed3004408b842b0ed231f4a3a8bc68ed321d45e091fd17b51d16145858d0022045c22f845101ae054401c945d098a013c1f3873f082a2db43d785470e9e1d8c8658be3192647f457d45478022045ca2e84c501ae180c309845305162db43d7858d24b62f8c5c692991925117e14580d70022045ca2e84c50856111c2a3947514ee51dc22f804f217a1d942cb87448a8f004422385470eca0a2c08b85970b1a2f0c643804b10ea51dc3a2c0d702a200e464488f1168d151e14580d70022045ca2e84c50b2e432c5e144518022045ca2e84c501ae2c1c85e828b0a4e432c228844708be29dc2cb8bc288bf0a2c2cb8bdc88a30a2c08b8b5516a616348fe8b6a8517035c0a880390016004408b945d098a117c2238ba30a8e1144145877f0f02149c5ad8a6d16c90a2e008811708be111c0058ba301ae0544a2e84c5039a06143a28b070a4e044c865828b01e23fbc5a9474581ae0544008811708be111c0058ba308a2151c01c874509c2464c3f8873f082a1b5c640474581ae0544008811708be111c0058ba3039a06142a3803928ba13142d1828b0f5e14aca468ec120c646043a28229077e1cfc20a8c228e8b035c0058011022e51742628c1b18762ee41138415208d0a2e005828b16b5151e2a3800b22c1151e08b86d71931149e3718b0728a202a222fc00b0c26180c229831d0a8e117c6448c2b0a4e0894621445f8a8e002c22f87450452089c60d445f8a8e107c22f47458c16180c005867d12d2035c008811728ba131418e85470c06184c229815100161da43a287e30fea228ca4645278a4e013c20888ac91e3002c2d185a7042a084c8c948ad81ae0544008811728ba13143a287e317c629dc5e448a394ee2eda293c0d70022045ca2e84c5085631fc43a94750a4d1fd601c841f0cce128c3f3876323f11da60088117063a180c309845301ae0544a2e84c50e8a1f8c5ee8a771785151e08b86d71916045c30186d70c16002c33e8ac71495117e0058bd2863b002c07080df1849035e008811728e2002c5cd83bf173a1b5c5d7400b8022045ca38842b008a184c30180d708a6))) (q (q (ReplayFast.packedGroup 6 0x77e0f2861f06f6077c00e86b30b3a01c4039833f10ee007422886e70082010c02286bd065e1e9c6a484cb1bd1187e00e88f50a7e23da2a3c6c90a690796021804503ca170447c41e588a200fc0218703041623742a382410c8a187c4bf81e50c7a0db414382b723ca245230fc4510c3e4372381c4510e061ccc31a8705257e246a399c07100ea01cc0378959003a14fc4b34703808601142e0870308a225f495f89148e07011465b873312290a2e3228f50803b0a2c00e870311411cce1bf8451073e18ac1c086b110aa3d7c3d589791f92080c3844705808a25fc65b898e8e07010c76245e580961f8a145c01d008601142e08940803b007414585e5122624442d485411235179644d84510d7a1b9c2f2885f0e0616a445947038b3a010402286ad10a215041b684e309621aa441e936d05a623d22f2c451008a01048e887050e050a2e228890d0bca0a2c38145e5921a0074430885f0f463b1c2f288d70e8a1ccc48f45e58bca4fdc4a345e59fa217940ef82d30d6a0dec84f474585ea0a3c4a3913511e51cce228803f00863f4446b824104b225143228621284a251c0f2863d07120db414388f30e630adc8f24703a816114200ec88708a21c0c35e8045008247444278ebd003a1ccc39886450e0a1c1a398c4510d7a213c75e895312de156c398401d88a201c4037807300ea007438284510d7a1c1c7cd87450c9a24e2382c70512a215544a6474588a21af47d7905d0e163e6c4658395124e092c95a4733807e011403a801f0082474432a923f26a6100a398c39f0e151c162ad856512ad1c0e022804123a2213c75e8451007e243c7a5890b0e064d4c48c47038c8a3f5448845e591e6247c2f28fd88c3f213c75e92d51229151e2a388dc8bcb23cc1c2891e8b6b24ac17a88e08b5301bc01f804500ea16d2228c45112c601bc01f804500ea16a44c885b59eca18ec227872d07b70f6c22a45a988a215044ba459b8b3a24922a3c25912f91146362845107624d3c2e785468aeb187c3138623268e25f22a3c06f00ea12bc01f8045089d114622888c5118e150489588cc89df0dcc9da445f8d52138a228c1c711350fd6393928285fb0bf437d43db886e12ba1a3c3851fb10d0e491863512590c7648a863512350bd61c381e4851f0e0c7ec40a7810e034405393e8851724f42aa893e841718dc9a341e5848218f48d64121810201fc1eb83d9098a16a489c812082db0f14032920b0fb2131486083f0818f039c063411782ee0b9496940c7884a11dc25740bb8dda1bc41c740b389b21aaa047c55513f901862a089fc80bf0bc46b6405d8046047202cd25f1475006601f85a70b4a0062006c6990d4a003428b401180160f542d8947322be0c845d9400d884a45d2000c061019e002c06c80d3002200045b38b4f052e2db45ac800d16ca0f142e3805916a601745aa80f9030e017c1fa84912305017e0068b6500160f5430984f109da2dac5b4847b085a473202ec00b001a2d941e2893325322d445b5819309e248cc423405981b200040088b6716da034c5a7829716b200345b285c700ba01448dd805880bb002c2d085a3008625e42d88b5680b303640008b550022034c5a7829716b22d9c5b6800d16ca171c00586990c16185435385a10b460164a2a8b570b620a645b0836b0316280c54681b30e4a2acc56f405996aa0a5c5ac8b6d0c2a1a9c5af836900b2017414c8b6080bb168c1a1818b1406266c2e380c701ae2d9202cc29716b22db402885a305322d841a1818b10fa280c4cd8f4d0b8e04ec4828b6480030384000800b0b4e00442d0908317ea01642d88c8880b303842d380110b42420c0008bf516820a5c60781cf00a200fc0488f4d01e2260c628805d00b2318c04787870f1a1d9402f8bc314d602ec5d3405f80be0c8c87a408f839e017c0f1825322910166008800105322d02000c0111022034c000808f00b22e140058011171a169c2d0908316f216c4030805f0d322dec2e38a9d0bc61b6440f86771dd23fe4129929a811f034c0008059170a002c0088b8d0b4e16848418b790b6200fc06785a3085a023c5ba881116f6171c4bd818116fe0c8456f408f885a002c069800100b22e141e28011171a169c2d0908316f216c401f80cf00a6057c041822d16f6171c04787cd21e5023e030805f101a178a02cc00b0022034c0008b8d0b4e16848418b790b62033c482842501ae11cc5c5805700160f5435285a10b1a016453b947516ee2e2426e8537099a2c6202cc03f0d321a942d08b750a2a06045bf881116f60c8456e40018002003623b80d680030004352860300224f9c37f800b07aa01445c884e30d4e169c2d09083062e024414b80cf25220b140068059011e2eb4105917a811f002c2e38ba517e6134c1ed405980160f5435284e30d4e0c5c5cc8be7180a0bcc8bd400d8b462bfa000c051007e02447a68011052e169c2d0908300b21a6435385a3016600047cc82991092023c06b811722ce00349a28be717e62fbc0f385c715c1045e078800b0b462ec45d98bb517822bac0e783c521f6280c08b879281af168c2d282b2801b002c04785b1012200040088f9900a200fc7a682970d3216842d18a6b22ce04ec9a2890503ce00345d58b9901ae2e92006c0911f321a649a281e7001616c40c28051007e3d3407882970b42168c00682f31306) (ReplayFast.packedGroup 6 0x1b44943425d806e00ec15c825c924b08cc19f47999f421e6412f49238d8a49f2426c84d1e9e3d2a490c571025a3d8c2b88ee4833b03e40ce816e8fbb1afc1f7864b0ac610cc25b87dd08cd006e00d8fb88b5f006c2d7491f8036527a48dc01b2499246600d93a6922f006c550491580364bca1efc01b07bd244e00d92848303006c0c04911803649c2487c01b22b9243600d90889217006c80d490980364062480c01b209523e600d8fda91ef006c7ee48f580363f7a479c01b1f450f4600d83d091e3006c7da48e7803631da471c01b1ec1238600d8f5491bb006c7b448db80363d3246cc01b1e1500d600d80348107006c04148d7829e2d8a12bcccf04ae37ca468c6a5274a002a467c6ef26e915be7998f4f0add20f62ce86b505a620f2466c6a50d361a849c248cb803610b47d348c78d924f820d1c04f03452316374900c8a4f036429348c381b22602268c4d100152096372882486ab1aec1aa48b38d524b8a443c653110d1dce02787728e0751c438144018af61002456c6f12045189e3139424914f1c0455647bb874a1eea2eac60f0ba900260a480088e0b039c38240a3887e028a12dc42704b5228e25f938a914312fc9cf489b81a24fa244ac6eb2001221e21b8ee290fb49bc786487785aa4eda12fc62504bd1d0601e920a841701547de400fa29616444808732801303cc088400580121d3c0548005001e082a2a6c54d098a1d020d1c0e116f902e60d1814901e613c405c919090db29a41b9837f14c921261db8e4e903f1cdc76382d5155217bc1a642fb8d9244c20f6c63907c63b140ee81ed05f6207c9e94837870e49ea40fc01b07c612f47b48f55015e115240dc6bb1e6d204631d8f0e8fc712e43f1480d8a7e225a3fac4b90a56137a3f1c05700a614ac36485168faf38c41df8e5e8fa7121c240861c8fa306d409f47cd87220e4c1ae83148f97140c81c47b382b22b523cbc15d027a050c28791028f273eac41b479188aa114c21480e7095d1e36326855f096e10cc3c4c4f30b26119a04dc09d019a12bc04d865524fd1e1e27891ce8ee7105418e40b382c602cc8704769806e253a3aec18702611d6e0698b488ea3034c5a243f186fa0dfc4d740b98eb61f2c05c800f07e11d2607991de8e8b05847fe4733832e0732398c44709c91c1623b80cc8e07136c0b1842b0a6a1b5492391f50e8212fc3c74635890a42b230fc5c91036119a2ecc0cb0cc20eac7fa44018036198436784010bb24f1ca1382111ec23f6c09d85188bc71b4c08545b581b248c22d4c417083e3a7a2bac6c92881132e00d86a31f6a3dfa263c02d0062060a261c3bf1cad114631f8247015e0a1a1a3c09903050d0e0d38ff0863b00ec838424d829e04c2051c24d0192028a17ec01b15710bd600d8fa8851f006c0298b7084b7141469b8031080d096618f91b4841700f420b8ffa83cb387c65f825b1bcd017e02f8e4d05e635920efcb29039901c6317872d0df5017e176805e80df1aec2ad8682808b193c91f404386f21eca020c2d30b3500fe23290b6803b17342f1401b803a1144022804100360964815828f0b5200fc48d898f12fe24b435e92d50b3a1acc16b806e807f010400d828f04b2007422886af0aea00fc49592bb123100fe00d84510482007401f884f1d7a4b5443b403f8d5e00fc021911906da451200dc86d00820074228801b0d661abc18e81df00e20d0c1a382dd0e0a506403ac32d003d01c602081df08a20c7400e84c500e201d49c386450c9a1924382820b126e25f44bc872d0d8e2c2c29a86d883bf0db41b88fd90685006e436804108a2077c16e88c300360dc443e401b90da077c168804105ba006c31a801d08a2079443b86bd270e3d04491885f0b3a4b6c49041e585a2010416e801b003a1144322864d0c920794a1582f5121e24644858b0b122d079616e81e512550bd622886bd0c8a0b4402082dd0036007434a84b512be079634e872d0c5e0bf436d401b80360074228891b125a1e241b8938728561914326864912aa263c49d8b0b1311077e228886d003601049b688770d7a0db400e88b30c6a0d1c450887d0b3a08ec76f84b51129007e1cf82b91d7e4b5200dc1df06fe18ac020801d098a114400d801f12221af41cf932b24424d847af892112be19344ae86f105ba24d42d186c70d562c2c26141df8a860072039cebf0e1901060ef82f503be01042288073119e238486e884f1d7a4b54468407383ca0104313801d0d66114401f8043008a0904039837d0c7e113c37a8287092a215c15b8815098e191433644c7803a150c4af42f5803a096446d853f11b10bae322866a80e700742a188f480df217c96d89608083010436381df09960074262807100de00fc022807300ea0cfc36f853512d612bc2274041914e01c4037807300ea21cc17a804106de21f2020c2f508a21ae40ef84cb003a07943598041131e24b431085db07360b5434a8a7b101e458a020c4510c921ae40ef801d03ca1acc2ce8071007e010c039833f0082176c4708919048218f439882868083007422886e70082010c02285b51aa235cc6b284c7065e0bac41f8909073629ea2dac01d008a16d419788768b6b134c72d42f583be132c0f2801d00e20104022807306820cfc38182f50b6a187c4684703808201144c7891b0c3f176c19793011cb5132e12c913d11c5)) (q (ReplayFast.packedGroup 6 0x33540c98ce49727055c0a58d3e9723165c2c68e36971b01440718082958b2c7c5624b8b9a8e356c66d819f1ab92e2606980e11a3d2d8e2ca8e3496af2d8c5ab8cd4970f08c411a8314970703640698c9c807f35746528cdb007e356244acb21158919c636188948cdf19c42f3866e9703165c71d475b9c76165c6908d610eb637325bfc645275e2ad49ff46178c0a185c22940ef818603ba5becd3f031e33725bdc2b7077a3e025bccdd7030e36fa5bbccd7031e34ea5bac18f1b0d1c4e37781410e26440a5b9c0ef01052dc66bb8eb1222a36f25b7c5970b2a3ab25b6c04919ed2dae0ed88dc879f400c20183cf09c5235e02588d696d3065c0c78dc096cf065c0c78d4496c7063c0ca8d4296c3169c30186a7253a0c525afc6ef246e05025a3c04f168d2d760538cdc96b7106c2f241fb80d607ea5acc8d10e5e1b1436f85330fea1bbc914413fa46e04fa5abc19119c12d5636f85330a5605025a9c54114892d4631893d4969f156c2a88a44969b012c01c85e50e6a13143b5853509ce211a5a4c84720f2432a5a2c03d1ff51836377860d0c0a1bb433e872e96830c140594b3d967a2d0411382191c0d2d0659e8dff043a384a59ec21b045208947004b3b9c12086470a4b3584524cca599c1a90a252ca68218034964f384473086671ccd248635d8920964b42044e58371135d2c8e6c1818f1a092c860c58189030e33ca58fc189030e063467e4b05932e071c4ea4799833646ca05cc4650171095e11082251bcd095620b800483cb079412a82568b77478c2dd46b38cba15e4a0746298e5a4a9a2ddcf65011e2bfc396872713e2270c5258a611fa23b2458f42ff811e2bfc3148b0523c60bfc4f889c31fa23e944338b1f14950bfe8f18b0503ba023c3cc8b2110c21fb43d58863102a207460c8b050c8a478c31486a30d3a1a9c35482ff060607740478aff05be0b4435e832b16463c5c0fd86df010201f410a851b0e7a21ac4df89bd0c421acc4da92070b762702359c64508b2126c872866d0b930ef41df8e488b77176c2e493af0b7216ec35991ed093e1274343816d0ab604a427a4b23860649ea590d1e3160a0774047913f0f3319144d8823b06e21e6258fc8af1f5e4adc7ae855b0abe26a452c8a350802285a58cc55514592c1658289f516321c9c9534b198c522c144f881dd011e2bfc16889b104760dc49e44b058c521a8c34e86a70d520bfc0ee808f23c62c143938a7c960b29844e3873d84760dc47e8873d04bd18a61818070811f0b744ff808f13f214fc4fe408f96320b744ff8b05140e1c9c504872d140a0b7457f89e1011e218c40a8645160a281c8908f95071228044d986290572165c3364b1985ba2c147b28a0696170f7401a408f90564adc2ad899b011e27ea582c2dd13fe0b740304aff85ba2c144f08aff0d3a0e7c504927d13fa27fc2a08727140d023e9a1808f14112c165828b0b072e27ac2a089e8960b1a7457f8b050e4e49f2585c39713e51f764f189eb13e2279c4f489ef09361f72582c397073627d257fcaff07320e5c4cc4aff85ba266c1ce89e086f30de411d862b285a0d324b7c2bd12dd2bee2aa940b0d7a2bde41e885e95c716bc456446b87de4ee423549398d8e24e2570c8e11e8918e62d086390c39132e35384ca808708ec0214adf8cb64152068c23b06f2447a00dc051003502e606880b895bb08c413882ce95b30764355454b81f210742a54ad7845200e40a9921895ab184c305848c813f026404f82b091cb05644724ad387ca13143d74ad1882e4c7c25047d98fb21d4a566c103259d2b26372904090370b541b786b110352b1e2fd86671099262e0a5815909e915ae2b5898a958b34040c78d7e95831b0c4fa4a9980562a62109c1d704252aee7f0898f080d2ae6517856514752ad635e86b90d762b5a559c1b9037a032c2c04a8d85aa2a32072c0e501052a160858a84955b268c554c9ff02d228ea550ccab198e0bc46594a9980520b9a546c2d3159907560ea81fe950b40240c14a7f8c0e18040288057092517862f08eb28d671acc2dc4a7d8d3a1b6a53cc49b139929b636493ee94d737346eb86671bbd29a62c8858f1d5d299635e832693231b1c7f14983845248e22a9c5531305263e018803305cd229e45385550ac229e24c5c169131336240c78d0a930b020403e85349307262c54c8b3293030a8c04e861c92ff0b741c2927692fb1ac41bb936692f30b7c0fd4975896a416a4b7c8150fbe126c9e282bb08d2119c20a8ac892d30b541b7834c92cf1aac26e83d50015258e93a913e92c301dc19f436585ca05dc1b2495f8d6e0b54a15495d86fe08ec853495985aa166a4abc55b0aaa2c9a4aac39b1e823b248364953861207e24a8c24324e5253e044816e929b08d41198282928f03cc8db454b829e152a40fc377103d251607c819b02e125062d086aa8b17058c26d858a927f03e4275875c927b0344991889a925b06f484e81ba8f1b21943f78fab07de1e32432c55510ca24b4385493b8d8e1b6a496c55510ca501c2a0892d0d7a27c2499c4ff0b0124b643285550e1a24b489e88650aaa1934385882b0d7624ca496d13d0aaa2194496882b15c524e674d913726521b6417ac42d05e924de363900a926b1b1c02283e70db2146c279493395b22c2c568492d8c9250a2495c23b0c8a0ae49b992de924f) (q (ReplayFast.packedGroup 6 0x2c431f80af0e2e23443778c2104da009430e9303010610e427181e9097a00d2610c71711a2307e37790db1f952dc63038bfc8b93198c5b889710b922e42105c8d118361c5c39386d10dae1bbc105827d1802117c18a8b6a8417306c38b88d10e4e1b4429886ef0cc6082c135827f0c3a2dac9b781eb097a135c22784af00ce23825b5d053071d082e60d853103b61b5c331820b062a0b8416f845f04ca12bc03384511615099655e8bfc84172af446887170e4e3d141c741db83b61c6438a85330a62099407482690416224e160808284cb099426d86630a62308a13dc22d042509d68fe889311e5099e784856a84cb076c38a87190cc614c45c787270a661b4437788d104ce09ec118827525460994105844f21a20f24864843b122509ee38a87190cc62e3c3778c1f11a203a4134827b23fe1274105861d088a117c5b584e284cf23442988b8f04f2099c13b861d0416113c58ad0d1079223c421d8b148ad74cfc1c741db8a6614c42b581db09b2136c61084db0cc62e3c951844e9843486c6108663171e1b5c61280e904d209ec61586a70c260c448bc926498571b4438b86ef1f8202cc79091ff0c3a407c16f818311c20ec4615889f0936220a615cbcf10d130963318c23971e113a610c663171e4bfc9f541db8a66234460d87170a6215ac39386d10dde308c074827304d209ec8ff849d0c3a111422f84e303b6308446e42ed86320bb45824c238a6223443318b8f0dde307c11882750876113c21c90d12192244c610c897113e150445b4c1fa61e2ff22b5c5330da21bbc13c82770ad6136c5a0c7130c261152389cb411f8115ae4688c1b0e2e09e429886d10a661c4c37783b1053230741d682c30582020c43f8897110615ac4344c1d82160d649bf4c1b8cbe4faa5e0cbc11c9a0ef47094c178c061854144430782c63c8418380b29827024c07e81828c0f181c81e4c118dde4d32607c42708113036135902e981743442274c0982be1c4a5f1c1631f812e565f18b94980b024c9014c0184de4c0a5ffc3bf077239425fec63f08a52c56489838e95f30efc1db8e249537191458a4a9195220dbc57c926315352fee32f82ae97eb2fd45decde31c1a0bc46aa405f80be2ef46a84bf99c2e36525c5c32f257a2e2c548837b15352e2e6cf8e4706463812140c28124ad2af6303932685df1bbc55d943c833f2e2c5fc819f15220bbc55e849b1585067e70d8dc9033e347205ccd691cee39fc6d78e7d1a4e333420a80b897eb199c5fa4bf99c22371c0cf8d1a87a700d446e83d297df106c20a8e9c97cf2f9c72883b51c910bb61768bef1ad20bc46f747619cc637f41788d7682a7054c3b042ed97de0bbc1768d4e97eb017c6f84bf18d62446259acb3526192fbe6f58d6305e639225f5d0a5046209c480286aa97d33aa42078ea297cf0edc1dd8e6c97cb06440c78d2c96db013c5b64be387720efc72a4be1a1ca4b925e3cb21178d2e6e06f8b9a96d32da40c3818d1b812da66c581931bb5225658f889516d22f763338bce97b710b41ed44078916109c203461b8c12186a5ecc14b02ae368a46dc10d11b52da65b48d0c97af4d148564bcf979e061c0c68dba97ab42b41d892a497a708ac7828f2494d3012c5344bd19a0e063c6c24ac5a55e0efc5624bc5978a358a5e1c19719cd123e5e18e49077a383a21eccf9032a36d2203c65d091e122c21e84068b5303840e687810f061d0c0d185a8979f37540c98d869603012c5804b8981be2e225e6cd7f031a366a5e5c1870322064c6e94b9382a22e4a5e4c0f51e45230e0c988c29643089c10f8225167a37b2002c49517922c842f28005195d2f1e59e8bc6800b17940028d9683ab07540ff85a70d552cf610a90c316792f2620b841f1c592f1e11082291bc92f1672c8da31cc6106c11385e497870eec1df8e1897830efc1dd8e1c977f00ec2d8841b20d52df61e390769603013c0268d9294d301340248cea8a4f038491a449d80aa08b404144998932107c02f8d5089332e4c070849d093234f41768d408933126417690d519be1e0c534449d96fa33746b28d490b2e0734024831d0f0512661dd8d4a86630cc424e841f09322c041788cc91b52149c6924b01996a34546c88527831e4c92198c52700b60cc45808da90446363a580d0cb0eca2c04692831d1a212c06583877f14d3063c91a4331844208a41988d9114d23452293c0390bca149c1788cef1962496c0248b008a4f179401c8cad19d20124293873e977b37b41778df0976f33c49574bb59a42063c6ce4b77830e3672534c18f2365178653485e096672ccc28b4b2396462dda5d9c03923352ec68678132912b225438c8ac496b7356c71c8e2b1c1e2d6c6cc40e580a203925d7c0cf16ce01440414bab8b6a32fa590cd5b1abe32946a98b211aad2d6e1148b5a964706240c38cd49207073c4814b2182ae08a420d8004950f2c8459181950322339a539ccc9168e3312537c3232365299e5338a8914e62a1c58e8a6e974f1ab42f54ba58e5e2e8e36291ea97431b5c5ac4b9d846208d418c4b9b81b2038465d4b9991c63b625b3c0d901c2034c64f493d9c1e0edc710446396ce118c6718cd519ba33642cb832114dd118e5c98b9908c6165c49e8a6f194e0c8465144639942118c6a24b99995235d42c6893c972f16346cd4b959c260edc7134b6796ce) (ReplayFast.packedGroup 6 0x43c421b842b10fa0f1c24442ed800a15fc368934485c3113ca2e842b021608940c14275a8ba2632112c44f005a10ec81442018b2e4cd202fc38d0402199c02f421397fe24f2100ca911779001600283f483ab3b9c1098314815b50740c181bc812b136c2d083070b81001626281410dde198c29886d70da214cc3938f95000a136c04a90ed23de2634389830701662f8c79082dd16be0754056807924da4d44047846311762f3c0cf40ad85ba47bc331949527b6019c06780ad1226060c1e19351112a21b41008e7f1c9236bc6f78e711c322f64112804b0076106c7fd41d58a6243b430d91ef0e321c540ea807924da4d449fc41d5a3de4f6c1584095800a136c29986d102821bbc331844f2896439400d8067151602cc5f18f2105be238422a8601012a0b740ea93eb076205fa0eac141000a198c26d844f21ca14cc00d944b00ce2a2c37786d117c63c8405982df11c211545f087190dc1025626d86ef0da22a2c0598be30a661c4c7ca87270dae025490d81bb011e22ec5db819f932a269458e8998812b1c642c181b901f609d45af4005800a1b4404a835f268a05fa05cc3f1138a0dec4ee40959f2a1b5c0a08663068e02e48f7819f06320c4c17082df1e2e4a8c14186cb00d6303c24c809517f5067e05c814123de198c29890ed068e00147ca87270dae07540dd819f25463ddc1768463976e08062cb8a66833f198c0028141017247bc0ea853121da0d1c1af819e83ab23443938c09037e2e820cfc7270dae1c040dd8895091e112c0cf40b9868e00147ca86d10dae13140a086630a3602e418c83131652077478b82830d962e748728b9b011e1f742e485970e7a26f205cc1410dae1b44002834706be306c7ca85330a621314377866311a20f3c6048b93164a07545f0829505323bfc1d88b67160a02e4198846283ab2c947ca866303aa439400d820103762c145db8bbd08970ae44ca41d59f2a113c0ea848e86bf0d1c0028f76868f001439386d10282414c1c840058e4e1b4436b853102821bbc38c871514f20d7c002926d00ce0d1c60288d109c6112c60843478126451c46883cf02161262002c1410dae1b4439387190e2a29e41af8f950cc60014189828321ca2f9c0a08f950dae1b4439387190e2a29e41af800506260a0c5ce90330d5225e2002c35f0cc60014590853106be001437786630c121bbc468810b18220d1c3704609a28e23441e7810b17ce512c033849902f2160a24cc8e116160f4a002d1fd1f2a00144208eff0c1212545b38b93098a0cc424c47cd8d4e2a12002c4951f2a1bbc002844f03ab135c0ea4005892a2e6c8fe8b931f2a13148a381ff0f9a1144002866717291f3624a86ef07aa0f7400590f102160ac4028809900690d7e7ca866307221f341af92ee96d723446054b2986260b845aa4b2197c22f9a53cc8d10dde050436b86d10e4e1c640fd8a790a661c642c186ef0cc62f9ca2580e7220a4d4256ad14706ca2ca253cc5830da2050453c91ef15aa4d42580c09527b12b5629986ef11a244124bccf950da21b5c29881410dde075418c83131e2e1a9c4bc86cb081129e637781410dae1b44393871903f612542c187151f2a14cc29886630a36234422790f1079e135c8688367256225e497783190c12441418c9351052e2e2c3ee4979a56212547ca85330da21b5c0a086ef0cc6146c5cd81d506320a0c0478b5f0fba077478b821517262c0439e8ad483ab07545928bf50c1329e44ea428392f20c62127c359072107ee1c881fb0c2a0d9a0fdc39107260b741278367203e4344141860912163b340fd48db8d4e1a9446d4ad599822b545e04b1582c642fa56ac41f18b124360258b6c90eb16a45f7923a8c872da45ee8642879710ac1e5878e8e2f267c4d185451355190e5e68193030e372a203c29505321b2c203456b97b6113a228cbc7164237841118e12828305041fa427f9e224d32134c6010c22182c9b7828684171aac6068451122507f6059830517c5050613f81fd0282197437786d70da21c9c9f5820b09b610dc1328457120a50f400c811916d60a648d241fd82821c6432e86ef0dae09fc21b81fd09b6099423d856b20ae09a432190d68ad709dc82b445f90ea2b5213fc1410416136c106c437258d082e0a086ef03fb234422b41db9342268c2a089aa82833e540fe87150e32076c0a086630a66439400d90568283076c105814109b6263437786d11219050610581fd03b62dc40a088d10e2a1bbc6118715183d05060ed81fd0e32082c5b885310e2a14cc22f84e3097612f42c18141204230149c49351171a02445ea820d0069099605780b124c9082e29986d10dde099426d820a84cb07f438a871903b61c9c36b86ef11a20994137827d1802117c18a838f06d6488c82b426591a207f438a81db0e4e1b44377844f09ae0994135827f26de18740128b1485070c542b541fd83b614cc36885310dde198c0fe84db05061c5a5a0c30f050d0a0e876863f16820a0a38bc1db0dae1c5c8d286d10dde076c0fe8717121b136c18390db28190a0e1418c17060d1c5e29981fd09b61b44377820b931a1c4a0fec1db0da214c4377866311a2082c38b90e5095e43b4033863f0506181c144845503a643441ee81fd05c2243238bc6d703b614c429988d11836082c5b887170dde3084189831908be308e13693029843)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c0fe901f0c0a1864a3d426f84de3baa533c957166d25e67598eb71c85138e02b803511ba0f1c271494d9a46029c663493d95f238441dc8e529213321c61486671925236e85691ef112710dc9c8487587aa002c15482a3260521b67a18f4705d5217607080df1c6d210695081ba90270b0c44947dd80a606ec43441d78cc24a3c5cc81d7055d0c6618c8a4f169e28e218ccab9169e2c6217fcd5d1af6199c6ba42e786320bfc18941d9a42a0b9c0ec82848eb72d6c1df8bc483e707cc87c4721a1f207cc13e8b728e27191455a8711954e19b231bc6210c4a26fa1a3c347137d18461c8838f04fa0c52304c0d9015116a61ac846281b7036c06e8e3a82a717940a98daa89b3037c5c140c39db6512a002c00501863e5a246cf65071d117e6ce81911c51112e13a92e8841b115ca2e820c880f38a46ce8e0314de3582061c005018618247ac817e84d31844300828704d248521fac0f702150e362d4923b10ea2fa21b1c57713660dfc503435f815e236c137c63f04de187217ec4372529066e3888e44827f0edc70a40c3818600147b2928281df1a9c35288f48187030c38d86090b06001437780ef2596066c23d813f053245b464c413f8a6604fa14cc3632915066e26d85330dde263409fc3f50db503be061871b0c12160c00280ef027e129c29985310db60cec0418869038e227a09fc6090b0603bc23d80c30e3614cc21b865d000a3d9481c813f05321c4c7f6833f046625347ac8b2503360d7a14cc4a7086e1974377844911a247fc7e58eea827f0e3c1c9863f1e22499c46d806b11bd03be29880c30e3618242c184370cba00147b286ef089603bc14c82e9207204fc22f848d00ae0bf40cf8b8905de115c4368d2b1ade37445d88cc285df242483f42998c12160c21b865d0dde03bc81c813f091a14cc29880c30e3600147ac872115760cfc11786ca827f0144880809111b503be22585330a62030c38d86090b0610dc32e80051eca1314377866316d61a9c354903917fa1d6c174907f014603bc5ce8299052a0a445d782cf0c3a019c31b891307ba04fc26c840705dd03be07786db06760e3443480828eb7182481c844b0a6600143908fed067e0e34119894d06bd1c86061871b0e27001436d444b81861c6c3048583086e00147b287130e421bbc5b585330a620014262866320721b6c409833b071a2a3c5c690d104ca112c3ad47219eb20e3a389c4370cba1bbc35383571f960e42061c60901851c4670185c71c651b8630093aa8c13001449145c984360efc70144d989b206245ba44d99a12061c67c448f807a00ec6fc42f385e6379a0cdcd2b1b66066c6e84481a2b20b9c0ec82ae88c72dec7c083bb1c29101e591841714d237140a88d39043a2eca1facfc1060202ca17ec0e905f90e36535818716f203243338dc286bf07944ca435d8b2e48ea198c30b0db50bbe5e88189030e33d2176cd6109a638ba0cfc19f1a1e063c6c64283a82a39120cfc189030e33fa0a0c39307222a3c80f40c996ee3732061c6c5000a1c8204ac3670721017e1819004800b0fd4176805f02c6136c26c86d1000a03f4784817f02fa407c0498a8a800b1bbc02f80c30da2058c39386d7085a001417684d909b64b2c32e81410192067c25381fb20fe025422491ef202e3bac787885c812b046425386ef012a136c331856b151629fc05982df0146126423b828283f704747e080291dd62a2a0cfcf7d07210326393871908f6067a061c05f0186001426c816305da197407e8f0902fe23040178f5302fa0b7447180991df64ff424640c380be136c0a0800501860d7c22740c38dde017c0b187110e320bb426c84db2596001432e81410a621b5c39380c3089e263488080c9150e0e44231419f950e076a061c3670c2a407c5f1405f85da030c0bf805f0da2414a061c3f50e4e017c002865d0282198c0618f7d0722067c21692e5045a2e7436586d127d60a64177419f880e0e3209fc19f1175030e002865d00be198c9f585330a621b5c176814116b207ec09f80c3003611dc9588f95054a08dc0ee833116d2071c4b840c380a219749f580c3054a020c11b81dd0c860cc64cd89950e7a26620fdc6630dae0bb45ac805f028204fc1c881fa850722ec5db819f833e266a0fdcbb703b504fe7be805f87ea0bb402f800503f611ec38887190282198c32e86ef11a2042c85c813f27b24b9209fc13f02fd07ee39386ef02821c4402f848103f61c6417692910dae05fc1418b6b06ba2f9a141c6ef02820014388805f0cc612040fd865d0e320bb422f810b21720ad4116802f1182238c9488b6720c61b5c5c9817f098a076c7bc8b6b25de0d741418b5706622c12240d07511a2042a0fdc00500be0bb40bf8719027f197479c405f87ea234402f800508f611cc17687110e32050437786630a661b5c393813f03f64ac4543848125ca3e545ce89a5132e265472e89a689032a1c23140e5886e3de202fc6ef02821c4438c86d70e4e07ec17693050a6614c43318b5900be076c54380e5052e2e745828b8b038e27aa064d10122922c04a4b405f8cc61c9c36b800505da2d6437781410e221c640fd93050cba07ec3318463150e014424080c923de113c7bc83dd16d643c4977891317ce017c5824463932a26644d5837f05722fe21c6c65d27d50d7e8f788c8868f176c4e04307889e) (ReplayFast.packedGroup 6 0x2ec0808479003202ec88080aa820347fc137409d813a040400c8027070a05fa04ec52b06060274080411f803214ac1c287270426047a04ec52b25060064297852b0d921bb437b83850e4e07e410980ab013a006c22a826b03ea3cf2109c6ed041b14bc9f241f98a56140c2c3847b023f0ecc08f41018a564a0c29583030202006437b81f9086e22b40bf41f98dee14ac18181010cc61b242968019095e4394033817f005e082c1c383d103f20f2c22a4101804e02ec29580190cc61bdc080809d03a60c0c456820d0715040639386f7017600642958303020202ac21b80bb08f23c6c30e835b08ae0e2a08fca87012d04062c380ab8a5e14ac04b93e51589025e4cf89a10a7e268a00cc52b00324a0c048c6d71ec900662958019250500fe30086f880333d9400c80278a564a0a00cc52b015600fc04b801906be468c07181ba80331c9c04b80ab003214b42978101171a09d408f80ab03ae09d4296852f0d921bb401f850509f606f43558b8d23de0244013843704c9075e1c491ee823f047c244809181c6024477c80d7054a08da08fc52f0a5a111437681d68203006401f8097030a0bdc5c48268812f0064280809704ea040204bc4f90a021bb400c82750d5602ac27f86f7023e113497f8ff3012e10e42e98471007e02ac331838d036e084c2cb897117290e362818b9309fe0614260890d17120d5c1c644718712244c0338eea871b04241c5827d1a9a0e342cb875b0a7e274c51e8a3f0bb61d8208fc6ed003209d4055852f0a5a111408f81d78122038c5c691ef1df243f411b411f807e0064055857d09f2140437682750d5614bc29684ff0af6153c37b836d09820e54013838926de023c2b585bf0986445c2cb8663149e26f44b8828a804f0d5c1c5827d01621e3c01380310106456411b40198a56198c0558447085a110c87688a30af61bdc376803f023e014c28384fd0a0a04ec0eb84c10122006401a8ad908e1075e02981b103ae124c30586aa823f02ac075835f0cc610b4876857b007e047c0dd435f82c641f41c488e8823f198c21690ed08fa014422186ed06be47ba080c6ed250d02ae29580ab09021b24181816320fa047c0808618890314ac37686c9250e0c0ea2e8a8a815714ac05542f78af6122c28281ba815702ac22842df82922d32135d2fd22aa12fc28c40ef889e03bc5fe40ab81564a0a077c3c925f902ae05580ef0196061433181d317361c9c134c08505fe2c9c01c83bf14d103be055857d0af606dc33181d309fe1404028872f0c1a1bdc2968791089e089413a83c91e36244c478838b0cc61e4487890e7157a174c77382ac815700fc0c284c1250602ac0dd87dd0a0e13f4282813b0e4e1bb447986ab06ae1bdc0eb808501de15ac1c5849505be4b72077c3570dda478c134848081574a0c37b803f098206142be857b0a9e14bc296850309fe140427c86ed015609d422784531e360f241ab92fd0f1e0c0c1c58721113e203444540ab8dda198c24a84af21ca019c07788f50ad6478c05590c91f9902ae8f1825306ae0b4424a8395121a1bb426c84e706da3fcc2df844103ba09ac31c90130c82183c055866505ed02ae5c983bf1b5202ac6b242f797260bdc4428a21141627945158a1f13f2273c35e882b086625544b7886285ef511ca038861077e0bdc2cf85f114050bde17b8b5d194d0bde3d186e70992135441f82f70d7a2722307c6690cda17bc39287a516123e9443394070c1d1e964f08a0923ca272a392ccb9014e346a334c82d10723af439d94070782183e3d289f48ad70d5c376839506da0e2c9b7808f0b7e130c8038637153619b433482b9068d130e417882d1d8e3af484d8b090476271a260c1b90a0606fa228c6c90db500fe364803f0db50fd67148d9d063e3852170c1a7027f130c09f8e28807f14ac01f41d381ce512a01fc03f035606b433181d30d9a47ac3928bd70c02183c3c841d3807e198c39786d10dee14b404c81a5035606b433181d305c247bc18380d685c31bb41c382e083a71bb404c805101ce512c53584770ad6146493783cb11f2074c238403f807e14ac58a403f8a561b2401f42e187ea060a084cb3d08a100fe01f81090c1a0d6413a810b263600fc084860d06b20b82084c4c102111b862bd848a8983140428381c0821300fc2968109020613f413a820b26361302084c03f0a5a070427c827504161304084860d1e3513061128617262500fe295803e84171bc4826403f8dc200fc2bd842d0cc61b44402806b00f210dc26083fb09f611d44a286ef0e4e2a0412781f104161a9c18a494586b21cbc37686f714d60f6c937934c900b00fc2bd852f094e10dc48d8ed88dc300fc2bd8b2d098310dc76c403f885a198c87290ed007e06bc27f86d10556401c7f48f2d1e561b84019878e8157211c01c876d0ee21b8c15d82b9077e02ac539403f8da24a0c393803f01af24f4042c58d149e28442b48a3a807f198ca2580cf085a43b40b3818509ce0db41ac81a701ae146425884c10306021401f83bf057220142c6894c807f00fc4028b970b1a211c4ad8cbc900b293c4ff8a11147615a421988050a79035e1ac84c7250618ec376842d080a035c32d8c1c8c0b022c4a2430794ea439c3028306891310dc97f848894d74bc407b86ed0216024c9368387030529a60ab8b911c6e390444e8b348c33)) (q (ReplayFast.packedGroup 6 0x277457d89f285df09b450c82ef072a3c7a177c4330d7612dc43287390f1a14f452d81670d8e0bba136c2dd0de22d44940811b07ba0f844859249110d046e3198b5125024d541ee83e104da091c489811b062d0a664ab8345165d0a0614c82f70532163414c828108720f2c3978a3714864a0c87f84b706aa298c52a89dd07361aec226c6b526f9112e2ca8e8286ab298c1cd86bb0e16217c763928306aa27147e889f286ab18c495580af016227cc7988239058a405414288dd03e22462140c299087228dc14083458aa2299a140c4391486112c39782990872298c51b84b709de311c1cd86bb0e16218c43092830aee3b2c31f8a550b3a4aac05789f305ae0d5441f83450a76113421b865316a20f741f089130236137c18b86a10501046e08c811b006a089480a444d8b3a1aec623858114321e343268a5b0bfe01142d585b320063a9a225c299087228dc5218a6325060e6c43284ef0d761fbc25b857713e63b2c16b8a5506aa0d1429d844b14be16f449a8a5b0f1a115c50c444b8b3a18845674439853215044fe8541148a15041b983cb0e5e28b41cd83730a82156c7c1928310be43fc39b885114790f2e2ca8e8485330a645268a4f13fe4ddc51d8a2f0a864aa41cd86bb0aca3e0c430885f0fda3b1c39b898b06f221441e5872f07a22c6c54f43d1a1fe291a1e5c39b1cde0f2c1d94299a6ee311c14c872f07a22bb457a8af3156e2bbc35d84b70d62150c57490ff15e216744288855151a20fa1e8ca4d149e28bc40d89d485334ddc14c89fe87934c2c42742999d0a05641e88b2b15862cc459f829905aa15941cd8e871cde0f241aa43d186323a1c2c28e8502b2293c1e5ce87073639bc3da83c9836e0e363a88d2a86bf0dcc4ff434f945e27544ff881b149d0c1e6b88e5305e237d2165c67305950c0e0058bbf0e822fca17ed36b149d0bde0308a06859b114c339861c8137039c04d42cb8cea18720c7cd81031e340a14cc29915110b262168680858f002c20d840f18fd0a6659f83a7166109e630586030cf509d63938f5884630b1c1648082844b0b2c1668082807f00fc38f40bf83820d640dd405f817e415a013c05f227a009a0fcc63126d107be19d808280bf0064525852b22d6006602f8019023f002c1ea898c80330064331842d171e047c7b8801901da10b402f86990d4a198c5c7811f0af250e40c0800b07aa515435386030a5614bc1ed827711d2241a08fc663003210b45c7805f01da125400583d528aa182c30986150d4e168430185a3056e079c322811f01ee0c1c7fc8637093a19b429583db105a4f9c1af914923de3af418a8029056a0e2c1ca85af1e863d743a686bd053229c208fc00b07aa198c39789870b42168c13a830300ae025e4a5897a80bf14ac08f801900be09e413b827108a6113c1e4842b0f1d017e01386ed012e047c00c852d1e363d9437b805f1e7a0bda02fc23100bd025e295852d004e047c00c863b012e09dc13890f903f1025e013863b0d9214b4376811f0032198c17b8f3d04624a8c56e805f044a019c04b81ef11f2250204bc11f0cc6006401386ed0a5a18ec17b8f3d2546439c96c86c90716092c1158beb25da13f460e83ab04de025a17bc1f92292508401692fd25fd07e60fc845284d7496c85a889a83f310e498c411f8032198c2168b8f086e009c376863b0526198c00c842d171e10dc17b80270c760d3c91686ed071a09ac27c850108f23c6c08f861d06b607e2135c663003210b45c7843705ee009c31d83070dda0f2c46582311e7a1b24295826b08aa508423a82fc8797015c76c438d8af607021a7c6ed05230a4414d861c860f4e4475c43038d920bd217bc663003210b45c784fd0a0e140c28280270dda1aac88182f711650bf61498ed885ef10dc2818505278d09d634c84e10db509be58f898903262f0a0fac0f903e909a6168808f15fe0d3a132c00b07aa43b4545409181220994527856d147509962ab856114890956069873281bb037412a400f81c2003a11bc4d70795084e3178938841b056449f40ff81fe1d120fac14b0eb906861b9868e828308cc4a94003829e000a06bc64b0c3d02ee06c876881571bc4488409d9c5237340d08e42812326844d685551345006601380910a561b2400c809d25061bb45499286813b14ac00c809d0c1a1b2413a9286803300647b28026803302ec05580190c1a035c04986c90a56112a06bc66301ae1cbc055860d0a56050400c80bb04ea07d488088c883eb14ac055827501ae18342978141003202ec9f290ad0cc61cbc44a871681af050405581f50a0a47a40fa8727003202ac0a0820d1212035c0f3420d8c1a08320fac019028214ac0558643012d0506228852b250602ac27f80bb00321c9c2c388db05f9047e105817e81af229c2b940bb8156113c878861721ce14ac364852d0cc602ec21b830714ea21f45fe86b309f218ec39781408177009c0558b9b0c2e14ac87382750d9200647b287270c76161c10680d7183a190c13440ab88a2027633186c90a5a006404e80eb21da02ac5359031245a1cba055c52b250602ac305852b0cc614b404e90ed0886006446d811f0926141405d411f8a56006428180bb8532025a055c6630a5a027422490ed088603ac055872f0dde197408040ab8156027400c88db023d02ae331852d013a43b4221844901d6) (ReplayFast.packedGroup 6 0x153c28d81d3137a0894118c44f08e108965258a4f0c8a1aec3838863102a26f431282b90cda3d4420f885f1d8e27fc11d839b269624ac1a88073130608920e9ca4f145e016452586450d7600942a7870710be3b1c43087ab0a6214cc44f93dd23c627fc4ea839b12d208e440985812732080c7e489ea80b30164012853303a60bbc298889f0b0208c40fc42ef949a293c517854f149620a442f873705933e545238aab10a1074e01282c9004a074c2c042c9949a28bc527854f149620a442f873705920d1486e89d48593153c5278a2f149a292c414885f0e6e27fc93489d51d9613ea144c6c305ae20fa0e9c5310a66074c0fc4279870e41ea127c2031f91089635d870710c2217c3f68ec71f1a13d45778693221d06861cd896d0e19009601280051f12292a012c51b004a28bc18c8a3b0342093c5108543044a2932127c51b0a6614c41274225a27a0892127c89f0462089652786bb149620a443087ed1f1a049c76741a1945e28ec012816703423b6c4c28a21162a08942a1913d1499089652786bb14960b3c2a18a4d049e075e86c838713fd068644f80250a6614c411881a083a73e4c11240c3909239ba012c0250186074c164853502ca0c6449841d38e5a4a0a061c1d3004a261428d8a4f145e288452583191476191435d85430e0e2934430885f0fda3e3409381bd03760e54061893102ca006c4bc40c3944228bc2598a4b030a1b5c2b5898b03ae09e406580c284f32c9c2c483bf02ea372a0ebc1d723de27549ee86b7087227fa0e9c02503a644f494141d3804a2c540b381d3149e28bc52586bb049e27fc18c863b1eca1bfc36b83591279093e322839b12aa3d0c4ea885f1d8e40944de92a707121b5c17341d3a5060096127913d049e009418c8a4b1c860ae488989bc804b009412786ed098a146c0c286d1149e28bc18c8a4b1476191435d8fd510c21fb47c681270376448406591c503fa292c0e9885d241a0bfa127c025098a061412782890b7a0c6449882790daa377472180df0a5a07f45e48d7c8513093c28d86d7149e28bc18c8a3b127a1aec25b83950e1621843f684f303f20f9c508804507de2922127c72f149e28bc18c8a4d149620a4721885f077a1cdc7ca81e990a2291a012c025227a06865278a2f0d76059c28d8a4b0c8a0c6451d8707096e218442f87ed1eae13cc29e83e7085e10cc9e38a10804b293c0b38a4d004a0c64721852d07720ef474c87b506b227fa012c6d7004a0c6449e824f0ad50096368872f0a661b5c5268a2f113e293c0b38531034227fc378817702f2247c18c893d06b20d8405980248343206c0d082ee804b18cc1228289258240cc0fc90ff01620f3c012808303d212622f8c6a90be11836363825a89f7311c27d8a4e8ad715ac72583bf1c35162665e83bf198d135e2c484d68c0f062485b460191ba137a2f8c90b06d5175635386a512cd174e03f8077095d16ce7fc86de8b5f002c1ea8a8a8b570dc48d3457991b249722bbd0031e2a472a2b9c5951bb115be382802d248915ae1de83bb1c2106560ca818b1a6106566e981951a1514062808bcb1b1206646c1455781ea4984990453ba86a387c1da8e288a5f19dc397452d9d0e0ef472145018316061c6dc44fb949a28bc4ff89eb149628ec52384b70d760b5c414859d0d5a3fda27ccd6b099a133c6b344d9886644b226bc5951c7913562ca8cd289871a5c36f44c18d3613721bcc58d06f112fe35d84ad8d7a279a255c6230c4a2712245c6c70ba911f62ca847c8913165c66844818c6e1c4a0c8c191032a33ea23ec5971d1d039607286030dfe1a94353869f0d32259c94144798b2a324223ac6451da614f2238ca4b13aa114e95f89ea88a326dc4f289cf257e289a227c97f035e49e2225c53f145510e616a836f26ad039689080e487c31bac4ac43798b2a3a521aac6af22310cf6311864512b90bde315895c85df27545518a4685970e6c7c1885f1d8e1cdc1bc41ef867a07ba14cc33d06760a62136c58d04d90a6625684ab0105090e12180348503163417b426d8b2a165c755411b83d6505a072c11b01ca0a04136872f06320a642c28e8685330eac17e8e6e84db4d7c08d8281053209b42a788d30aa509b6140811b01ca4d7c5268299149e28bc4de86bb0c564a0c13690ff1422291c32686ad0d050a6637882452502154c2c08e831d0e198c4298e7d0cee19cc16590d70c0d046e0728281023629341bf837d137a28ec52789d5145e0c645259309096e20a40b3885f1eae14f421784331e8a1984508411ba5062934378837f06fa26f451d8a4f13aa28bc18c86bb02364c2425b8a1102ce10cc3fe940084ff10cc3fe939681cb0a0407283cb0e5e0c64225858104db194c378928316a24a047ad83dd07c20944485888711ce483c4b340e585020394136858d05ee16142a0837f06fa26ec1a289d284db03942a08a2d01ca0df41bf872f050218c42a086f125062d4c18c89bb13a61aec122901d04da0e545078f830c9a218c43087df0fda09fc51f856f04060eac32a82c525564404157427fa6121bc436380450c9e407c13f83e7096210bc3c440e5946e290c53182ef096e0a0414c872f05ee16042c28c47086e4a0c97c89dd06f627147a2847913e6039457d8a54868b4c240d7901c85ef165475a42ef94c60a641408c47096e4a0c87f8a5505de))) (q (q (ReplayFast.packedGroup 6 0x9dc24e82c711d2525c8f781fb1906131411a83310cee512c22c8493056a153c1ca87190c1e079c0008617090229640b68303108903de468800d004e042476d89850b7a03dc89e82ce82130034013800b07aa0ef436b81090e562d4418c858123090426084800b07aa2a2c08f800d085a0994253802702c614d426283bd0dae168c2d293fd0d321a7c2d0916112e211e407b949503f647bc10a830f0c5a00040e4830288f31cbc0028a5f03ff15045204109801a009c08f842d11a214d40af8147130a0ef436b85a30b4a4ff48c0800100160f542d085a722c216f407b8b6103fe042418184d312e50ef688385a30b4a003401393fd0dae2a9400583d50b4213844a5898714a100360068a9c86c318b414b8b4a828330bc1de8c5a801b0d8400583d50c26180c22a91af023e050423c8a77001a241430185dd0dfe00042d085a30b4e4bc4268908322a2464c266859518a60ef461344cd8b46133452444d1801a24145588ae70c2a1a9c2d08603062e0a1427c85b10a5e19dc2fc85e5269213444eb45dd80160f54309860308aa4bc407b800115ce16842d185a714ee186400689050fe216c42fc861f060628942ee8a228c3f1684268854514a917e62ca8c8e8bcb287468c8afc8b632b9c2d08a21148e28bc2688afc88f311e42f2414195ce180c314862f0b4e187c07b814115ce002c1ea85a10002165455f8ba917be323c5fb84d301ea24742d889430bf10ebe2c183af0b011336005803d0fe22ac484984cd1f8518be573928315261cb400585a10b4625c43174639836a44922f2cae700160f548b48a2089f3000400583d518ae2e7c5f68bbb09f2088c2f2462fa09e323a316c04f00922e121b0c69f0c060d845a186298dfe4a0a30fcae72505186613e81408c2f052c0ab8bb88c1f06d496545eb835e40c2247c03d0076123c2cc8dfa8b93172459d418f831e06240c38cee8bab006400245bd91a24a0a2cfc8f706d5162656a8179006905de10e8b46815705dc05591d08ac70d641c5454b8d921bec01386dc8a5b06d409f41238d92455c536812289f7455c3fa43819cf6163c1c040038096000a26cc4fb09b23ab420d8ea089f7107420b841f1d49136620c84211d4512ce1cf86bd1252447209bc5990a9502ae29584b90d922ccc0bc80aa82470494091907d026d12368a3879e88eb1094257447180f225821e8c1650a690f2632a82c50e5a19fa17fc38705fd084e396864f04250e062cc8e7c86b71bc42d186590d8e4ca43638f0f06b6242c355434f896e11d217fd391228e238a165c6bf0d862b92020c6c300810ac632d82b084630e6c4af40a5a15619b4052842f2795083e10792fa83db0574882405f8462404a02cc65b00bd009602c802503a70ec45d14025945e016401283af0b9e0ebc1a78a111476293452583af0a8628844f582cb03a61ab47ca8a4683a71b0c2b186230a86288421984b70dd23e54523859d0dea2154427883f0ff60b4429e816720cd009602c81d300b20ec41a78a4b070227fc5268a2f004a28843579358804b016436287bf149a188c5088a2f14920fbc35f859f0dde009451d84b705fe27544f583970bd607b435684bb148e102c8858e6a870301641d880591f621c9c51d89ff145e29342a18a211f2a27ac5d38a46869f1c9c362803e85974d6c80e8aaa83db0d8435584df09ba0c148018e6a80b307b489e805883db07b402c82cb05df0e1489042cb80b2292c527864503da28bc4ea831914760b2c35d870710be12dc37389eb107a20dc52342cb88e226f20f6ca4f13fe07b402c82cb073628bc35d83190e16217c7638629137a3f444f542cb93fe275416a81ed00b2293c51786bb0dce0e6c9ae8a7b0caa0c6451d870b096e217c2cd8ec7148e0dd44de872d058a18b20f6c9ff00b228bc5278185149607b418c8a3b096e478c17789bc8593196497d41ed93fe275416a8a4f1496191451786bb0dce0c6451d8707096e218442f859b148e0e6c1128f951441016651d82c900b207b416e8a4d149e28bc2a18a2105962aac1a7884f2616059c969434f949a0bf642883d0859707b402c889f004a0b2a164c1ed00b229345278a2f113e00945258319147620a42a1885f14421cdc16482cb870603920f6ca4d145e293c4ff81ed137a0c6416541ed93fe01645268a2f149e0c6451d87bf07363e0c2a1885f14421cdc76581e880b329344ea8381069e01640f68393265d07b63588a4f145e1aec373889f05fa27ac169831914761c2c2a184b710c228843d1859b03da291a1c0ca4d13aa293c5178167147612344de83c907011236517834f147612dc18c889f123e1bc40b38a4f048a123494084d91421123631f8a4d13aa1ac452786bb14961234311935b0d050d3e1a78a4c8933195462784ca891b2c3c21b8ae281af0fbc06b43538dd60d4a227c48d0df90d8634c85d486a3214437a862b137d0d1624a866e85ff1ac45644231a0063c120ebc57f174a1c8a02cd35b26122aaa012c02500b2074e1d885ce80b300940028a4a804b016489e8a2f03a628842598059149e00942a781851496075c4de82ef046227fa177c6bb0c8a1c1c42f8ec710c21fb411d839b269624ac1a8898b02e9075e01281d300b2075c5278a2f0d76153c52586450e0e217c51084b30736478c4ea82258d6e10e20e9c059227a01645178a4f004a) (ReplayFast.packedGroup 6 0x41a0a2c74318b2201c0f2837f0a99050e722821d020f0a9470140cd80ee19cc5da407b80ee36740c98e43019201ec22f4037986600dc2538cbe80ff107420884171c7e38cc717848509fe400a03bc18500ee390c0cb818d033234846e68e2902063fbc04c85a902f501de33d807f0a1e1b7403b8a9480ff01dc0c2814480f717ac23140778cf60614018802901e203ec0818dcd0312062c6908e29019e01dc243847b090a38ec719804f00f644940a18d611c7e30cc03f82a5054617248f884c510fa4f7a03dcc330a1e12b203bc1031b9a062469080fb1ac2041c08280f1005200c433d8e3f030a30cc066807b00ee039c71d8599083a050c273850f161a13149ef894107c919ee0c287cb0cf5033e06780e1019a11ec71d467b82be0614721818d1dea373233ac14b02a236743458d608ce7061461984a68ce3163412a46298c523692334c37b07e22772332c02727f5194e32f871e8a43133c29041d19dce0744796923e8b5716ac4a7412f81f20c8c097464f814205f22ffc473056516263648a6d0b1224ba2d8c4ad02890d5625c85b086971b14393927d1345097e2be80248443479419782bd0966473c4b1421f9daa3af41b98569284500362bd82210a9e003451d8a4b148e2c3c1cd940710be3b1c431859d04be1bcc1a586890d6a087c9d489bd23c627521a5c6210b3a2c3c1aa8a110736501c43186eb086617fc1cd940710be3d5c51084b50a7a0ea41a543558de61bb42ce839b280e217c7638863161e14ac17d82d1043e4ea437682fb0d9226f43fa91e30c95097e1cd940710be1cdc12f8a4d06e6446212fc6ad1499091e3569118801b003451d422586e60d52006c22504be292c1a0839b280e218c8f18f2f24f6003412389bc84bf2c3c52682f70a8626f47658a20844b292c4ea825f24d6501c42f864f044a2882327c6ed0d9214ac17d87f50c9711ac2f3cfe72659089625a822507531af44f5425f8736501c42f881f149908862be8a4e843f17f4219834d27e22c420f1c6450c4a0dc411d81410572409412f83c10cda088420f8157017504ae1d486bd0dca1ac4169837d065e190c325900f10a21bd42f385e91e8212cc430812b0f461eac41f90a105f23f2410f81cf03c613243b392b88c970ea435e8855109e1eac75e832903264172321c32f06fa1ac48f283c10bce448c3e1462f8e4e4192316c4b90d9214ac3fa83610a2e0c148ab45658d763f542b284b71dc1091e3ce823b04be07748284243848e090a0a7c14f01e64904423462989da13ac72f461f92ca2822280cacb14110b1e2808199058d0ef631983bc8c3b1b2447c852e8c330e3c181839083db0aa43014001800207b208dc00102350a460008290859b000416641fd800207f2080c0010201082e000820a8c2f00045be461580024412309c0012699183e0008be28c1700045704603800226022fcc00126fd179600089268bc700043cb45dd8002178a2e5c0010fa516f600088ac8b6f0004970409b8002026a2d8c001119d02ce00080b285f7000417d45af80024a1a2d3c0012841169600088c68b4700047ad45a1800216da050c0010141115e00084568b3f00049174589800249622bbc001250114be000901e8a2300048ff429380020a4a27cc001244513860008fc08217000408544d7800247d2268c0010a2113360009130895b000488144a78002440224cc00121f9124e0008fca8903000486844798002435a235c0011e4111560008f1a877b000478843a3800218721b0c0010d550d3e16e859e86631c1c7cd86bb14650c5e1cf89f2862b19549de4311a28e1622181c63304820b145a092aa840b08142e542f587362782165cf43285e12b2163c501031a2f2c6c14195858e06640ca42c7832a06340cb8d0485870e6c4cd42b58d5e2c4a132cf411eba1af44f7421ba77627e2107c565069d07ee125849883cf146c26b41dfa6aa15da0c0d38f20750166161805882db12ec81a414186e224aa090c6bb0595047e32d820e8213192c23540f78dd22bea04bc15903bd017620988d6808f10340904043874619c200ac62b0085004635f878c801b26f41b889fe801703b421681808003002c01e86a70b42169c00680f70212025c0f3801500da014c023805500ae019c03480010c2e07ec16380110622420ca298253023e19dca258c5908b205b45b2401181ee042404b801500aa07ec02b82c7001600f402380530002185c39f8b07002201a402e401180ae015402986a70b42168c4c98315234223b447d88ff00222bac6218c57128e2eb200ac109012e1a9c07b8015062216842d390830b5d0056006801502c6042410d88cb042a0424852800d012e41f48ab86170281086e084800d002a058c00583d50c2604744bb802901d249920fdc1fb0452087460141fb9886086c60a4015812e042407b86a70c06264c18a91a10dfe23444ee8015139d079e8c580978212003434c86d702ca08d40f39197023e03b427082f51236002c1ea85a10b46261c04b41e781ee180c084800b07aa184c35385a10b4e079c18b908308a9079e084800d02ca3fb20a0c0010016168c2d284c50a561d049fe8c7f23020c0a084c0f7001a042436b91a48213050407bc00d001600f41ea86990c16184c30a869f0b42180c2d185a5004e4ff408482b728aa0d8407b8163131a2a2c8a18495085a)) (q (ReplayFast.packedGroup 6 0x13410a8079030a055c30381750176116424b8e3b08ea18c474d8f271c5e106c72240879c660134196808701660b846e640b3809a055c1968215016603342c6852d1c8503360c28175039a32fc3be878311de1f540668e2f088e38ec8fb92131a4206cc72140cd809e00f4207923a8167034c69081b1027d021e719804d030a30cc6ce814d001237340438e430b1a05d43c38cbf01c2033471d4087830a01341968d9d029a00246e680871a4206dc09f40879b3a0854069808703ea4ecc8e7876d170214fc37187410b6a38bc2238cbe810f367407c804f042a139c2768e3f130a13143a08e2f019e136c3af8d6111de054c1f49096809b085403e80790102061470a88d90466021c04e80b3025e066c71d80e11bce00ec701804d18662e0491d815902a238fc6b0870305064bfc2e085d7167104be70a80b31c760384043809d0466379c01d8079010201f446c8e03009a08540c2835d029605640a88d9d1c7e48746b040b3810e020405990ed0caa1ffa059ce150466021c22382831c5e02747228079010201f446c8e0308b202cc71983c51ffe0fca059ce15010e111c119807910b611242e182831e06390c2c68a46813b391420f841b1c76111c71740879c2a01e4040807d11b2380c0268e45197e021c04e812f1c8606bc6e6817b083e108420d84151c7638fc7178e3309fe02ca0bdc215017504be70a8cbf01b208cc6f3803b00f2020403e88d91c0601347228215030a30cc0bd8e3f025e106c20a8e2f1c661c0c1e38d610012373456980f51e7a16349af8f22825f061410a8e1500f2020403e88d91c0601341198de7007632fc06c8087013a163491d409d80c6052c0ac81511b3a38fc6b081b5068606c407d8e431b9a453c69b8d2109ce38cc0cd8bab08ca1f641fb4087997e03641198de7007601e4040807d11b2380c0e7804d1c8a08540c28c331c52021c690812f1b3a06cc0d28e431b9a02240bd8e3f032e06340a88d610e0638bc1418bab0e9e1d2c3c5877723a60ba476e84c521de02720cbc41f0836105471d8e2f1c6611dc1e3850524490636701804d017505ee0ac84210b1e48ea097c185042a01e4040807d11b208cc6f38e03039e00ec65f8e29010e348406c8e4502960c8c0bd8e3f23b61dc409a812f031713ac6e681ad1c8505ee0a581271c5232fc06c8e4500f2020403e88d91c0608cc10a817b080e131429d802707a105ee6f3803b009a30cc3818e2f08363e4439f87711dd204bc94d8dcd24020792043c0d91c0601347228087016e1d643ca820704120c8c2e2819b1b3a096c71f81592219026e23d809a813b3734721809d0a6e05c20a7c5752345050e01b81cc81b7042c98d40cf898a136c8658d60819b06f40dd82a3055211e2054c0db011242bc05440b388e6400a03dc77d0efe1dac5838847051a432a004c03700f60024067858d1c8647f46ce80b3132e06bc06640b3819e2e042c68e4325323484069800923fa3674216807702ca00dc6198143035e38a457f84550a6a0cec36a84c501660d842408e451ac2101c25d8e2f08360b7c9088223028b07446f341438012033c5c0842d00ee059401b8869028632fc97880eb088e40ac04189a504660a0a0a1c037019e2e042c68e43253209ac69040cf806e268c004807b00ee00dc61989d5004a139c0678d61155e36741a184fd0a0e38a457f8360819f208c86385c10506291a004c037186638fc2ca80cf1b3a050c0048e4309d600940a785891ac100260a180cf1b3a38fc2ca815900f601dc01b81af035a348406981cd0efe2c1c0048d61240214ea0a1ce3f0b2a00dc4d140cf9c7e165403d8077006e30cc1a180cf1c52139c4ea8aff09a238cc20989a31c7e165401b81a51a42034c04b410381c2034c71d801b1a4101ee174807700f603346ce8103028647f4721858d2706009c70f86fd26b5050e03b80cd1b3a3c1c6b08e3f0b2a133c06787f51441033e0128acc819b38a403b8f071ac200dc07980cd108e46d4273832308e219e470188d902ca38fc3a48595160638cc717914d1d8103366b0815100ee00dc3b6876b160e1df48658527098a133c71d8e3f02ca10b429a80c9804e14ea03dc07705d23c1c6b08151006e0d0c6ce807b1c8606bc064876d0ed62c1c3be90cb0a4e13142678e3b1c7e10b40b289a30a6a151401386fd1355032601b82e900ee0d0c6ce83951e0e35841968c31185a211c8da86c30192132426793f31c7e1f0c0b283c1124a0bca064c077006e3c1c6b083431b3a19e442384e700f6390c0d78151133e432c3b28b070efe149c71d92991a42034c0e685951c7e05944928e451bce1dcc7198473079d01ee03b83431b3a3c1c6b08037186611c433c807b108e139c27584f11c7e38cc0b286d52456249408592090af20bb42e08283005a00cc2718a2280f701dc1a18d9d1ac20544619876d0ed62c1c3be90cb0ce2230c1768d2110ea32fa03bc077027e0ba4231856322262a0203bc13f08c640c409f846306b238540ab80370356069c0d78d211b3a390c338877d0efe2c1c0048d6111de226c6098cbe806f071c066807b030a01dc0648bb5006e36740c98e43253238ec03f8099019e012c22f8675028a35840a18f9125ea1d9422c80091f5a0ba4238414380ee117c0a18bb4828b32fc94c8e3b006e01fc07e92011046387c6f38145042e) (ReplayFast.packedGroup 6 0x17dc8a0401b804a268a009c30d0455003e3a7800f0ede0132007c74f0ec60cbc09940099eca00dc0ed809d001232fc00786e30b69002600d8e3f001238ec2cc8046801300ec690800909ce006c71f80131b3a13ac72184ed1c664724717800f0f9249141e19250808f021c004c0470eea1fe400d8e3f002636740a581850012373409b8e3b088e38bc20c85950a49011e01d8d2101c6006c71f80131b3a06140238063049a211c0fa83f501e235846e692051dfa3bc412091ee801f1db40238e290026367403183231c06003c3bf801b1c7e052c01d8d21030a30cc15082a708f238ec070924a80c7006c71f80131b3a052c01d8d21030a01340c58134808f006c71f80131b3a00ec69081ab036e37341068e42801f1dfc65f80d9001e006c71f80131b3a052c01d8d21030a073409f858f036e390a007ccbf01b21db43bf801b1c7e004c6ce814b007634840078185039a163c72181ad036e3734714853b009a02241cb894900c5006e023801b1701018e0ce80770ef5006e023803b1a42003c00d8165027e00ec69081b721c5011e0098d9d007634840078185008e38ec00d816302ca358470a806304b246d47148321020d018e6b08e150eda1dac583877d00c6036465f844700f2373417690bc80f300ec69081ab027d018e0098d9d007634841db90cd1c5206ac6e64047802636740a5818501c2011c6b0806311aa211a031c0131b3a011c6b080e10076348403c81ab1c520edc70a816500c6390c0a5818509e238cc0a1842700f501e60318e43002636740238d6101e603840c28dcd10163c8c8ec8787239e131471984e7084e0f441978e1480c7004c6ce80471ac203cc070814b009600ec690800f030a06b40db807f1b9a38a48668f23076e47648e78783098a385419184e71db605947018e4512360c740a2404781c2004c6ce803b1a42011c72181ad1b9a021c8e74047813a058c0098d9d029606140238175197d011e0098d9d0076348400780e3171a246c2158e331c5e13c490f849103e9004e01d8d21001e06140d98e4300f235840ad80b30206006c71d85910026038c5c6891b081a10ac7198e2f08ba0f1456884a10f0a0a0c3f381570f8e38541868046802700ec69081b31c8606946e681b100f23584059815b001e006c71d85910a6e040c7148185186632fc0ba80a900c6055c2da80131c2a1d3c3a587530e061f1c3bb87eb101238bc0b984a10a920ed41ec834908c2116c41240b39c7e00ec69081b31c86163c03c8d61029e009203cc03b1a4206cc721810f00f2038406c8e3b197e111c0598e3f27be163c3988a208167003c0af810280f301e401d8d2102a206cc72181b1001e06140e6813f0b1e16440ae8e3f003638ea03cc03b1a4206946e6877f160e01e401d8d210366390c0d8800f02be006c71d85910192009201dc03b013b00246e6408789ce009203cd0911c7d01de6b08151030a1d8c3b790bd264207d402684c50a3a0ba419784e71c7e38540b286790a6900ee0b380b5030a30c461680bd0eb21d5c3b1876f0ef201dc10180871b3a06e40a581f5009a0e54361803b1ac242f499089750c0900ee03c8e15017a1d5c37180770776387c04e82571bce021c6ce81850eb21dbc026831b03ea1b0c0b380b503720e540dd854f01f2052c3bc808b01a601243a8860502de0cbc25b803a813b0c3c115825304fa46a465f403b89ce1e2c01d88430e860d3428f87b71c7e1fb42c584f3081e38ba03cc185017a021c6ce80f9029623bc3ab87790dc6034c0248079061a0c2c6f38e1f007616ac65f8e45013a088c39a4087817a23bc3be8c33010e02cc0da8e43018e385407f80cd1c7e05642c78254819b03ec94f92a106c1031e477877d02ae19c2059c087017a23bc3be816701a602d40df813f01f606149c185030f6638fa043c0bd1ac205443ac876326420ba403b800f106a38541318de712763b9a03bc0bd0eae1de43ac8763011602d400781851c060aac1d880871ac2054407a93210ea205bc0b882e906de387c03b8d9d036a20d47218e150aa2163c2aa832f1c7e009c56d4077830a35840a887590ec64c843ab877901ea05bc1b790bd0d6e05c425a876f186230b48da832500ee1e9a043c0b50556380c05e87570ef21d643c5808b01a606140438e1500f20c0418582e9061a387c6f381e10166367407c837102dd02ce0c28c33229e06d427384d10b4a390c7198e3f0b1e104c04b40879c0602d415580bd0eb21dbc0b3818502ae0eec3a88e1f010e36740da80fb18660a0442081fc810f0c84026407982c2003c19f40778eae1de43ac8763030a30c46168d6102a203d485e932104c605bc0b884b506de4fcc1cb8db0809b052c84c400f801e3734026832d00ed003e059808700f202040078449018e16542c68e3f1c8611cc78184ff1d361022063c0b3001e111c717803d018e348406985d1009a055c0438215030a009491d84e70832473c71f85051b39003e0638d21009a055c0438e3b1702009427380d30116003c8e78e430a1a3672063c04d02ae02cc0438215030a30cc8f780c71c76033407084451c5e165c01e8417113a48ea066c04d065a30cc24982a9027d031e221859f018d02ce026832d030a32fc04480b302ae16d40ba874f0e961dbc3bb813f036206dc6ce8e4301f2460c2a88170816734842e88cbf010e)))) (q (q (q (ReplayFast.packedGroup 6 0x3444f342078c8a27ec4e8820905aa0e6c1b7822113cd07de0fb8206847f19742d1422b86ca058210bc217203a0eac0f78a2e842f28bc4fd820d146e0cf44dc89e70c4e15145188ecb143908364fd81fd10be279c7638fd123c626e2104c9d103fa218c10481f7146d08260fe912910bd081e43181fda5aa279a0fbc2070dda279c0fe8209103a28cc4258203102a1f7c0f7864508ae283424d855f278a19bc19885ef0bda188415b885f08d228c476380b505560e541d589fb1f3a25a41b681f713a107f651985db14623e540fe4207840e08264dc8701063207bc4f38f6d10be219c763873b102a1e74447803b257e27ec4e8838525f1081e376870108ae2b7c4f385531eda21843d5912107122744127848a83fb287429f8a2c83df071c04841e583ca29120f3c2c504824dea0f2d4451455078e2d890390d1643a20dcd13d037107862ca85971a69075e25e82e506c106e60e8814f224206e48958a608373075c9698275070a277c34e81b914ba397452b81db87c63fca0dcc3850dda047c46f86f70371075e1c38275138d053e0e891211eca25fc08b83ab029e4b4c34e81d70e022d543328ab283af1b5c7f384de83a3074489e8a2683a34f7413a8a2b05de198c22841b98496045c32d9339034b01cc1d1419fa5f211420cec4370b79066e2be817f007d066607f85188107020c9c841978b2e3a420c7c72720c1063624d805283170eb42e740238c8a008a054c7271245028e16a839b06de50cc43b409183b605cc048818b132a02a44cd80a3132e05cc4d6839b06ea0e2c7d2886700e2501c4d4418b8dda09040c7818d1352062c2bb899c831718f4120818f031a26a4162818b0dda065c9d082af0c060f220cbc0a902e626b40c780a3132e0b0c7ba88610f56080c7e48998831f05cc048418d82e626b4322818b048202a40518997031a0b0c38688610f5626641d988171f9106364d18173135a1914054899b0146265c37682b705860dbc052870d102a217c763896908ae17bc066899c831702a4320865b134e19844ce8655135205cc4d689a30d72157c383885f1d8e21843d58863102a1f7c24d80a3132e266c16a8999074a0dbc4b48fc9215217f49e285c708cd02a605493dd132905ee32d92fa815305cc4d680a3132e266495f80a88147028c8f18994814718ec0548173135a409c051899a82eb0b5c1a64173a256076a054d13d1351008601080a8805300840144077804201da0b7c0210c390586010831080170084005415d80420d3a0a9c02105fd053e01085f0829b0084300414580420a620a1c02103dd039601080e482830084409413f80424b7209bc02107a504d6010860a82670084265412f80421002091c021122d047601083de821f008448941078042243a081c021120103fe01088f881c7008447340838042238a039c02111c101b601088dc806b008401a406b8042020a02bc72b00ad01a62ca848880cf019c74a85991d21019e2c78e7280af194438e8f8b094a44cc2e7871b0a5e0ebc25c928280ab0e1c1b440538c8a1c42028c6212785008e7d0882d0515008601080e3224222da010c021020621fc0c2836d01fe0e5407188b700d2019c02a802300a2014c035806d10f60b5c0838871071221cc08e833f065e2e4c08788bf00ae1af4120886110be1eac76383290d220d3483685f50bfa08fc0b381bb0a9e44f44578073056e4e6444181231e022b1c4554123912242c43f188c51115043e1d880fe820f21ec010810310fe03fc7e88fa510ce0ec402bc87b01fe0e5402b88bf25aa22bc0228f5d1155040e1d580fe804303fc01180211dda21a4081806700da01a4035887300a2014c43d833f065e063a081c86901fe038c45b83850766038c45b805300a21c9c0cf40ff81fe008c010818300a2014c543938910d103fe07f886925ce038c45b806700da040c4578107117e15f42bf889f000a12bc3939442820f019c036806900d6038c45b927910e64f7443892bf10f5040e071913d116d03fe0288053150e061446040e3913e150444b40cf8c9a0bda066c647276103260f3858d1c79031e33180af9de602ba05ec37313c102ce2a08a4a815f0ec40eb40a992260d82052c7b910c6426a051c6450c4a0ae411d8fa106e2050441680a4813b0034941408797ca10f2014c43b0052090c05782cc80ff1a2c307851480f31444051403fa24200fc31e852b206e01e4376838b060a0bea01fc52b206e448401f858700f21bb436482fb08d60c143f1838b0c5a120c1fd847f04860e8a01fc03f0e323d9201fc6cd0e4e00fa03cc0790d9a0d5403f8357007e1c9c03c407f8f8a1c6437e407b8dda0bea03cc6ed05f6448403d82510b0e10fc376807909060e8c37b8f6480f70b8c172858711421f8c01a40798dda18b2006cf65001a448203bc0cb0af60eac08b914706220fec5cc400d801a1c9c527400d801a0e144ea89eb070e26f495f872d149500364ff800d137a1cb411d8077030a0db4525834b149e191488f89ea801b27fc03b836d23c61cb43938025001a275416a8a3b149e0e6c09187f5144212d435b83a90d2901de03c8a3b13461cb43938a4b149e44841b683a713fe25fc03b40798e5a1c9c5258a4f224205fc1c28077870e275422989bc80c7374438c8dce809b14ac00240478cbe0eb49f5403b8c8a0e6c0f18f50806f) (ReplayFast.packedGroup 6 0x58451792d710be43fc39b81e882c308040a9818b149e003451d8543162e05844ff812b89721b24297812a831705840c589fe82c3003455583410722054c0c2834102fe28ec0b483a71ba21cac527412b93aa04ac4f54153801a067c58b816113fe268c00d81530af6284412f8a4f147608041af821f109e0bf20cfca3b0a8608020b0c01b1476003410086f102c20b7417d818d8a862c5a0b0c9a302a6097c527801b13d61af42bd8a110c9a153c4ea8f8f134627ac0a9825f149e0e7c1008a3b1346006c0a9857b1422153c2a187a105a61ac412f8a4f0d7a1934273870f10c21eac1be832f06522d2417c41538036054c364809d097229b40aec52f09f5054e7c48a4f13fe28ec006820113d6189c52390ff24bd04be326855f08d1048e23e81af04d9023e57f8015011d040e01189d481af176c06b40c18c8e271c00f88630fbe205423393af07ce48fc1a340ab9376010e00e8a44807715445074023a1ba213c39b8ebd004500d650c8f3314b5007e32292d5006a27841cd8f41097e099401d89e3025e007a01dd2d5006a27841cd803a806b007496a89b100461cdc01a89e3202202441d5901d139243749ee89f2806b4b5400e89b100461cdc322803504ca0e54a08901d022e27240a990dd062d00d696a824f0c8a04bc0604023a5aa00d4127801d1362008c3ed864500861ae44f780ab0183024496889e88157191409789e913c610cc2b4846707ce445a021c6f10c8a1c1c4f4856908ae278a01dd40913d1008e0118035a5aa191417a870d13d215544f540238046191400fc09125a2007a011d2d50c8a007c7ea89e7092a4b5400f8819004650044f1812f019617644f794030dc1008e96a86b913de25ac4f1849b13d5007e96a89e8803b008c00e803b01561aec00f8035049e00743228863102a3cfc04880350b2e009200fc37f0c8a0e7c88e9221003e218c430868904520cd43ce88150f560cac12e80431e7d02ae01d837f003a00d40118645111e22340558f3f13ce007c1148335008502ae01a882d1d7a07f201dc035003a02440128035007607dc51b40778cc20e8a01dc035003a006c31282b90d76156c2cb8052803b00d432283a1003a1f0475e82ca803b0e8401a803b003a28dc1bf84bf162603043568a1d1f2a28c200ec3a10d76007495f80770182071c055401d8076008c4f983a10c8a50bc42f873710c620743ce862505721aec2b88053083e0dfc86e8851078209740e181c504520ce43d887e9003a3e42060c37f056902ae1d08645285e218c3ce80230c4a0ae435d857100a6107c1bf8b130782097434386890386071411480ab10f23ca2055d42f10c21eac35d892106563f0a03bc18500eb07bc1004035806a024403a803b117501d601a8091074201d47ae88670e760ae433187010de60dfc1e0832d02b901d601a809100ea25ac0e38a4880eb01d4055807713ed01d605580350122191417b807480ef02ac01a80910de2278c95f89cd05ba0bec5058a0f0a8601d6081803b838e003201ac0ab04a6198c03b886310be219c3ce88151d8e1cec03a896b110200ec01a89f680eb030403b88670e76218c40a885f1d8e1e74454803b14060eac03a40c1818201dc433873b10c6205442f8ec70f3a20742e6803b0046176c055857b141e27dc4f18a131f2a4afc50589cd0a864be41c28a18818301dc433873b10c6205442f8ec70f3a20742e6803b0c8a3cfc24a80ab01824afc09189f7139a1bc416e92f905f60e145078a0b0a862862091c0cb2661030603b88670e76218c40a885f1d8e1e7440e85cd0076008c2ed85c50c8a3cfc24a80ab13c6032c4f089ed252e200c2ec40778156008c129866325aa048c1cd89e3019615ec09789e113de1bc42ec8f3b00ee1b242ed822d04f60b3c97280bf13da250428580c082473d74322870d25aa02ac273822113d5040e50c896b14b502ae05580912022218c3ce881510be3b1c433873b02461bc415c8625019a3d5c12986630d9227ac0068161065a007c1b6837f0cd20b7417d810314524c1c52141618e02057636494588247048c43c803b13c102ae31280ab024627841b8823b215610cc4f441238c4a0ae4322911d10c6217c40a8ec7019a3f444ff40ab8756198c129803500ea1ae431282b90e021b240ae94590756048c12982b90c4a198c01a80750d7205741c9824b06ce19a408b832d1fce007c05589e913e6150c0cf415d88b21c0400680850319048e36486f105ba3c7c17d812306da1994196801f13d227942a189f280eb27bc95f89d91e3e0db403a8664806b0eac08b824b0d9e401c9c983ff0422058401a8179018a05741588eb91fda1992011c6250572094c1758023106220bc416880f1eae1cdc75e92d5048627844f494010ad210cc34686850d7214f480789ef02ce27cc32d897f1322272482f89ec8487189415c82eb105a3af496a88311e6a008c322824307420244126824f93ce4e044f4424d93c604bc4f089ef0bb21ae498e42438c4a0ae4175882d1d7a4b54417873710da501c7ae86850d76403c10082218ac207f404889e3025e27ba100c00d1499010e0708200806f0b5c51d8aa90ace12dc0218353006d02a651780a9040f082451b40a9840e28e451780a903dd085e27084e4840f081c51a913d146e28bc104c5411459081e32289fb040e083410b8a371372)) (q (ReplayFast.packedGroup 6 0x16c00985971d0203ac216806b042a136c73a803d012e00c426280071b66052c02580650f9e04ac1eb8e7907864842009c09b0035000e04d80970062022402d84c50a36017473a80e50b2a004c001841d088e3a0204dc089012e001c6d98c5d030e4e7427c8dd08007001c6d989a3000615fc27690031cf1004e04481611d12089c111821d1c3e37cc70582730025017601883d500ba05747278e89044608746f98e0b061a2f4a02ec08900b6131404b8595000e36cc0a5804b19961e0c01e805d039a39e40c286352739022604e805b0dfa131404b800718ba136c73a800d0b2e3a042168089030a026c9ce40898b2e3a042168ccf000e36cc0688dd101f202242da874f0e961dbc3e3877703ea04ac0b884e71cf21504239893303be001452f40d1a53209ac69540c3882e0f5c5a287c9042a1f9403584a301d20aec004405b80b6027608a8e8480b7003462e81630b2e3a04216805a812f3a1c2c6800c80b7151c2d7404f888e1824667403181b2037c6674007801a001c2c68e86800f00c41e5800703661f2a003d1fd1ba2057c0038d2b0312013c73c80d11ade054407a805b0c7239bc1dc8e1f00163a048fb87590ec604441748fec80b747f46e88d2b0312212473781b50121013e0038c5d009e18340af800718ba12b43e880c2809f1b540004031800e034c0278e7900b647846e888a5012e00c4695809d02a205ca04ec1cd0efa23bc0704097800e016c8f08dd1114a3a140ac838d0366024202dc04f1cf2001c0698e4f02ae0274742812d01f612140d991c90ade42b49658e7526c63a04667809700b6037207dc04f1cf20274742812d000e034c2e8914f012d02767278157009e39e400380d323fa374404e81cd0efa23bc0188d2b01c3425c22c943a8063109c0d991d50062477204ed1fd1ba2109c00381850312477404e8d2a809f013c07081850f9503860708e4f01a235bc0a880d3039a1e0456b8e8881c3013c8fe8dd101a235bc07a81510072001c06988a5039a3c8c3be8783098a23bc8fd8e811d1247dc0d18177044e34ac70582971c3d0346003914e809f001c8a78e850826013c00380d31ade025c8f08dd1114a202c1748102812f05847428d6f0072056491d8185271e0c4c0814007812e03842818e850a1a39e406985951c9e35bc742841302b2139c003409781c235bc2818e850a1a39e420984e701a603ec0c281a9036a3744737809701ea0ee47eb8e1f01a24d8c29140fb98ba178a070c0fb0a12143c62e80d309ce140c742850d1cf2104c09e84d7098a1a2c0c2859511c9034e07080d901a63a0466791671a5504f60ad80fb027a06d40614173a29e35ba096c41d025a42ec74040df98ba038406f80d31d02387c69591ef0c7e110c14941619c9e05761148e8882a7059429a84ff1cf21054744412d8826106473c83c71ce904ae1e2840f07ad00564f789f51362192400a41158b2a0032068c23501a1001e01c84cf0a422c343f987f7000e2c1c7c883370229034621480ed051d027601891d480c71a7418284e0801b00dc04e89ff0402003403189bd152e0344427908b10a22c5c52384b90a560f8c26e4063801a04ac52581030402018c068884f10a2446452386af02a503460688037268604b436686ef020600341008ed504d213340c68a3a80c702741af8200806f02744ff8201145e006c031836d13d61b0c0ae8a470d5a00da0aec09d00c600341c88aa30205018e00d802501a202744ff8201025a05fc0ae835f0732018a0aec01b145e28ec2b3809d004a05fc096810313d606049cd412d813a2ab2068c09d13fe04ac5258201149e03444f583a506be258a068c9eb0256292c5278645001a040c04e89ff040244fc068885f137a1cdc0968a47044a054e7658b16825b04ac5258a4f013a27fc89f88610d7a0b5c10086e50b3a1ab441f85391475040e04e800d150627544ff812b14960804081812d17e2213c76a8399155241b2081c20113aa1ac404e800d150627fc0818a4e825b268c9a1801a82074d9c4f5409d8de2040c36481730139042e36484b902b9040e00680250206233481c914f09be4a0a081c201001a058458b86af0216293c0958a4b000a1b144f5801b145e04b408189bd001a0804555839d02a63dcc1c9832d208a14ba0b0c4c5004a28ec0858161149d05ce25c82fb0a561fd40eb852f0bcd05864f58173073a040c4de812b14960ae40068aab009a1bc41008899113a28bc0f1812d0d8612dc2b381530726442c52388511fa6215419a8333038a1fb427a8fc509ed054e1d68dac8217040c4de812b003a292a081c12b149608040a98a4f02164074081410b82a6293c0958a4b0402040c0a98a4f0256292c32289eb0d7a0e547a08863102a306410086231f6e291c356810b12e219ac2dc82b703ba3bba085d3090de21b1c32d92c5021604d20a9c3ad13d640744ea832f040240744ea86b1048a27ac378812b14960df486e885510b2197c02387a30e76097c850817303ba0e741e082b720ae0ab42538abd093104ae0b0812b149e1cac699412b9476054c100812b13fe0d7c1d3412b801a080451d81530a862c5c0c5812b145d062e0b08655077a10bc00682011476054c2b68543162e090431992d7096e217c7ab87370a7a43fc0998167148e504c1b441619476054c00682011556062c5278543162e) (ReplayFast.packedGroup 6 0x27a4430885f073e0cbc35e82d30f5610e42cd832713fa28f4101805512a203fa067c0cf03c903fe0bc80fe819f478c008800d030a139c3768555227a044c04c886501163eac44288890436289c06789f90c8a218c43082d513ca068488f88150f5607240e5832f1f924794259816b0bde17f422b821914163ecc2cb93c5082a119a089c53f03a10156122805480674c240bc816e801700cc015800a8223286c52e83ef1471042e11d83710dd6191c24d82b91e7e18944178ec70f36209c812834d25be10c421a82db05b24cf42da40fb946a030e07d8a38816f29845028231144d023600386630dda0e241c380110186280442f839b1d8e41b44b485ef0bfa023411e84570cc6030c43087ab10c620543ef800d0c8a284c2af849b019a4f140978467057a02dc3ac89ed0f2a43ec7e440798e5a01e40384105874a4acc764882a82070e7c4f1408f81da3cbc93d808f1e7903ee00e89b881f3074437480111446279405484bf019e12dc57b40f586f60042079c057148903a61cd87bd20d9039e9c9911704222452072c007012103861c482e681770d8c05d40df8cbe3ce202dc05b1b4a369c2748da081bb09bc0dd8090817f024c8f7817d017e060a00cc019136d03666918ce505e2344a01dc5590075035608c84db026d03462f08024819f007c51340c3803e294a060c39f13e102ee1c8800281430e3c06840998a020e7c17a408f8cee2b7203bc6df0d8e0752032c0911fe201940488ff1032101be2c6819680cb34bc6db405d832a06fc048402fa0ea026401780fd029900660068043003215044e24019803244ac4e34019808600642aa800c8033003400c89c500731504021401980ba270c32287010dda18ec890836d1f2a26fc00c86850d121ad4383801110c6217c81388151d8e26cc006839b069a08e42fe8039136a10dc03b40398c6e4f1424d83470cb6030200cc04300ba270c31d8f6522423e5400c89bf0b3a01744e191210c761bb4021800d003e218401c9027009e26cc10684b700c900e6008803913721fd4364864b05f500e64df8043096e023a00cc9bf06da191428d8019001a26e49fa84b70aca1b44430803900de0044047c0f7136101be4df859d204e26cc032c065136100e64dc93f510be3b1c43087ed10c620741f386bb096e18dc4df864510d621bc34486b50022409c4d9839b03420d344c5808d02d608f480389b113820d1c5bf803907d60fb424f8eba80bb010c89e80971389013e17d83050fe9010e0278a411376010c02e8f65137601bc0018f59072101764dd804f148218947ca8a3d00ba29143938a4300de1ab41a88857102a0284006405d809e015e520801d1375013e4dd863100ba10dc25288d31ef2153c51e8057148a44f452186ad201e213c75e8ed5033a013c4fe406f86da0dfc8908a4280bb017489e8a4280bb26ec3158a0f00ae291432680cf06fe27f4378805d011e43fc17d800d147a01bc516405d93760044358805d13d1015e4dd87291486015c1bf872b0005015e1c88057072502864dd82b9019a071c507809d83a60242020c0410023274c00680c3001a028400689d3002215044ee401193b6003405d91210dda273424d809b139602744ef89d30ad210cc326839b10ca3eac23383e70c5a2744809801113b1026e04d809d13be4f744d7801d227a276a069c10b14d902ee06989db013a277c05d89dd003a224c4d740d3801a0286050913d13b903462778002813b02ec4ee809d1ec9030e29f89ce81770034050c54113a50276393809b93a6277404bc5410019022e29f800c811316141634079804e1b2436c406f8d5a01ba032c6eb0511017635e937080b7049c314404f86e6508a025c0a100f100f61cf864280731b0410240378c6207ea018c6f103ad006e3768810802f108c30b40138a6214cc035400f820a4562005c10f0042133408d80fe8007003400183ca800f071c006400380063a042cb800c8007004c6e880071b66000c6b78187001a02442c68e870016393c1db800f1cde06dc695808b002e134c0278e74802f004c6e8842d000600342c68e87000e36cc0c380910016393c1db8e6f036e34ac0458d6f02921e641908463065e382c07686fd0aae1274299925e801710b40098003001a163474380311ba2001c6d98d6f01e605240b2800b00123a24113801701d6039c6678d2b00360554089401b8b1a3a1c0038db3000635bc0a4804b098a054c05d4017844e001c6d981870122000c6b780f3029200e402588d900d6382c11983b91be639bc0e781b71a56022c06a87592432005c08f8e79078617fa009c01309ce000c6b780071b66006c5a48037199e111c2698e74806f001c6d980031ade03cc0a481310ed61df43b686e324b634ac94c88c31d0d006e0038db3273a064c94c8e868027004c94c842d000e4e7404881af1cde006c26283d11091006e73780071b66000c6b791b3063e393c005853a80273a1c2c680368007016c26280310136000c27380131d02006c73a84db1d0a3f5c20e88e48037004c7408003012e00c4044805b098a001c6d9814b00960174742816309fe14a473c8597078a030a009c003012e00c4044805b098a001c6d9814b01d6004c73a805d1d0a058c27f852900d639e410a87408027111c044400380b6000c74284db1cea004c20d8e888027000c74281630112))) (q (q (ReplayFast.packedGroup 6 0x342ad86bb0e16217c763800100ae26ec038836d01ca0eac4fe89e904763e72007c00f148a00341d881ee801f3d943968001001e44ac4e3800d09ce1bb453082b9004a16042c281b5036e11643308185075628244fa93cd04763f4439e81cb0f723b543ce87c125be0f0491890b70e9e18ec21b879507460a4414f8ced1206345a012d12b14c200941d580e4804b0004007912b138e0ae445e88b902ce00342a884e71412187c9e68169021608ec50d89f5213a1b0c7e887b90f6e24b43ce87ed024e453c96f8f6b216e1ebc672400fa256003429f9121001e28241ac81b901c9003e006912106da00044e384b70aa2409411d87b9180e20542f9800f227a2982007c5971e7d0006013800f0dda014c03c800100aa0eac86c83890cf211c401280db0da61b5422b913d095e0342012c00100aa014c86c838908e219e41d582410c7a041c0338287004a3fb2033c00100aa43641c483ab00a62084012c44f004e000402a83ab0f3e003c012807900a61bb439685dd04da020c2e940558002014c013863d0dda05fc81890650bba05f4327809305364162000c0e500f2014c067800f00020e1c18c805500ce1b5c04440679d32016e1dc800880ab1bb400083870712009c03c805300aa02b42ee844e80ab0b041c4883500a5000603c8053004e003c31e86ed0df61b4c2ee8055000202b202ac00f004e123402986ed0c7a1bec2ee80830dae01c40128079203a11c433c84af00ce0ed41c040538c7a1bfc01380cf001e18f412986ed07120e1c18c817f030a004402982c104ee09c402a805b03560a6c2fc80fd00d1016e1c380530582015413882770712009c0bf8011030a033c007831904a6016c14e81c122ae01a655080a701b1016e01380cf0c7a1bb42fc80fd01320c1a02ac0270f3e05fc12080cf001e18f43768581035e198495a91530c25014e013838702fe0904067800f0c7a1bb402985810b9606bc9d14053801e0e1c013817f0152009426380cf0632090431e86ed127a24c41ca81ab034e014c36386d10246015423c8e8c80ab03243308119077e016a029c027070e0e2400880cf001e0c6449e8053072a02a426381670c7a1bb430983610c82196c33084b1081604843eb811101d227f413f89f680a70e1c1c480270dda1a743e64027819e003c034807f05d201549ee80a3072a009c00680cf001e01fc02980a901620dbc046895f22c9023603f8053004e028c00680e5001e033c18c808d145609b42b984e5088e165426a87af1af102361ca80b1019e003c174831901521aec385885f1d8e25a42fa800d04820dbc16a8a7b0f56029440a90a90e5a18f437f826d092a023405b89e5143e19b47e4832f01f20adc10185950b7e4e6473285d31041023631e86ff001e02a435d84df09ca12c41f0808d07c6294a046c3e3011902c600780a913fa12dc058808b140227e41f184e48147014c13c8079011300341bc80cf0131009e03c807f05d2455c0068053011209b403f82e922ae06f406e8053227a032c05185d3004e0492044c0dd001a014c31e86ed011207b413640a385524152044c0cf001e0224048405380a601fe8f1801080a743641c3836d00a6444c396807f1f2a038203fc07f03ba003c86c83870152033c07780e70d0e12dc52289fd01460cbc4f440e7a1b20e1c02991130da2146c0738f950119039e00780a901de033c18c800d0dda039c058c00d019e27f450480f713c101fe00790d9070e444c1b686ed00a614c429986d70e5a033c18c800d0c7a16fc1208141050e038422b80790162512c03f40ef819e1aec560408d819e023452b40e785aa1bac2ce86b50b3620ec43087ef27ea13cc1f38457200e0442070c00f0152033c5308a41140a294c35d8099096e1132029d1130c7a039c37f872d001e0adc36b86ed0bca038400880cf063218f41b6838704ee09c405485bf016e079435d808d0c42014c24a80ee81cf444c36b86ed0bca0384008800f1db61cb40678319001a01e42b5836d070e02a405b807f08ae512a03fcb27077e2e4203cc0cf001e01a6449858080ab419422740278dda11042e984c1042d003e01380ff00fe015403c8933001e4cb2024c069014e0782007c02700fe4f7408d913d01ca06dc86c80ff00f224cc007805523c6263c54c86ed0d3a1f34006818509ce094c23886791e06101408f8adf067e051c0f0804904d64e4c0738b6f052a03c45c48b63044e01a413e8445091e13643a18fb3057e1d643338cc31b0d046e07f802700fe01e449993dd23c6026402a898f001a046c2388679080a084c781847c823703fc013807f00f224cc996805480f3003c02a869d0d5218f408d8516801f4f748f180e5004e015409c81b50a0606cc00782ab1fda4cb2013d3dd23c6039402a86a90d3a18f403c85130a323b5c013815f027605040ec407980f218f402a90870237009c37f4079a3c603fc9ee800d00aa01e4a1d898f02320fe403f93dd23c6039404c8055001e03fc006837904da06c45c78f0082330acc13640ff81ca15ec0068055272243640138f1d08de09b203fcf7101ca15f47c291e3001a015431e8727031e152c01384710bc211d478e403f8dda01fc01f85a080ab0154067d1e30c5e1c9c22740558dda0bec8f180e50022033c50f86b700aa44f45204055a3c6004437686c906c212c452286e7003e) (ReplayFast.packedGroup 6 0x156c38588610f56218c40e802b00ae1b6c551832d007e2994a02820302f6016a018caa3007d00ae16b839b0e1621843d58863102a1b6c1968a651546080c01f82c900a2016a00cc015001a02a42ba805d0a7e01e200ac00d007200540ff80130d2e1a7434d86c704821954162859f01ca00647739395274206ac0d8831508f24aac0518031021a07ac03940198caa090434b80b703cd005601c8061002a0dcc2a08b5301160e6c00f801910bd0056045801501c9006639b881f0031005601c806106e6031c2a08a0f0c8e126c9a180a9007600543ed873724d2006642880111d9628f200ac6ef0cbe124c217846707ce0fbc9588a3e802702c4006872b00c2026401a801300d6005400c80bd13ea278c4f7855f0eaa02ec4f68aa300210066058872b006a004c03580150132003403080ad12fa01dc008885f15461cdc00c885100cd00661b98060802b02640068061005600542a28541003208ec0ba8fa510ce01dc02181e480ef3ebc7ae855f142901ae01a8039008b0b140fc401381060b140fc80ad008a02c43958083062a109408f8709006a02640068061010a02ec00880bf016a1a8c00980eb00d6050c26181630129004e18a81e706060c2403b8665002615042a28a1e816b0c5421282410caa167c23c83cd03ce100c1848664815b02c43958035014b2d4c0064083807200d6058872b01320034030804b00de1af416b80a50f7629ec3f787ab006a1c241018a651f920cb4008808300e204142af855b00ae25ac05440838dbe146c02283e701621cac02586bd001a02fc33280a90ab613cc25b8078806b029403780b10e56012c006806100b6192488f9387047217f40388083006202c4395800d014a01bc030804b00b6192488f82390bfa4e1c0388083058a1af416b809914f63cd43d580ad040629941968665015207e401a40ad81621cac037804b00c20294324938700e20b1488f85fd0f763eac32a800d27424b0c9ca83b3016a032c06281b1036e015c2af846d02120f9c0cc80a881070b14319806f00961af432a8099050a3b9c9d09395076602d406580570106165c3f040a581621cac0258655001a01841b6802b014a18cc1628241050a02fc77393a1272a0ecc06581b7010602b42b540bf8c660b14120828503e24aac32a8045062a109423c80eb0d46050c03591bd0625019e2a08a3c80c3003403080668177207c42f837721363e7c76140b98a860062000c0270002000a005c6f10706002a05bc479062902c6699800e815b18c40a2867c8073003401c808a814f00740384001800202e2050c001014100d60008034814b000427740a38002186204ec0010955025600086108127000404a408f8002099a046c001267d022e00092828113000492f4083800223f2040c001116101fe000872e80f700041c840798002290a038c001138901be00089f280d3000451b40678002281a02ec0011451016e0008a5a80af000450c40558002297a029c0011169012e0008a62807f000452a403180020e3a009c427002612a41e7402b80020d8a013c001072500860008206801f02ec000c00f000200344dd853f00020064007c0270042003c8958a2a801f44ac01580270042003c51c8031007e2822018c02b00020d04025402b804e003c376802b1472013c890402b801e00c425c86cd0a5e066c9f6402780560004013804b87164482013c04b004e00ac010803fa24212e436487f5041606e401f404b8e02003c000913d01f500ae007802b00630bbc054402b803a16ec03d8027801a00840008a1f03a215544fc9109020a2792010cf650e5a1c9c006853f000203ca00dc815068a0982007c01b0042016c007401b81ca1c9c00780990042003c1ca86ed0496045c00d865b049218ec0d2401b80423cec3968727004e003c00684e70002006c0558a9b006210cc24d802b138e044479f879308cd00ae2fd802a8063040c50d402b8002296400e89c0804f003427383190076157404e40219eca1cb48958f65001e0e5400680011d72026400d824b0156008434e86d11fca0dac1c28f0921d2044a010c00f22563d9404c800122421bdc010819d17c10086376912b1eca000475c800f09ce0264890838509c23fb437b8615003602ac1ca800d0226008401582e322922dac36f4021806200040ce813f0b0247bc05f805c80370304530400f8036003c5228001227a015a00dc727004d003e7b28727001a165400d86bb001a154425b88650fde44f400784e700023e340458019003a049c385885f1d8e039431d80011566059c834827f033a285a00dcf65227a00342a8800f09ce000453089c7057204542258a610c76000437691210096389471185810da2076c7138a570bb6297432c82c906b648fc00d8f17071611cc1fe90f10c3608dc28880208097448431d800d0dda012c03785810cc2169c53a404b80024484530863b0dda4b945f0808f01da020408f84370cc2067452b810107b62974149804b07160f7476085db1066043c5c380d51d2d009e00780258d8a194a007c00d004a0004007853f0031003e012800d0a7e44f4007800d0c761bfc1b686bb0ab61c2c072885f1d8e014c0138359029d009e2fe801d004e2812029c00f227a003401288650e72007431d86ff06da039435d855b0e16217c763914102ce06e4502823b004f3e744f84025801e)) (q (ReplayFast.packedGroup 5 0x39400192d302f2045c0048005000e030c00080ab096e0c6408e801d14ae00b42ed885514ba27d43f6865b0d8624da00ec01d0171000e0078005000e0b7434e88df14fa08bc004800303e600440118a570bb64b3452e40098086003c002800700d2012c05386bb003a007c80e886100221eac01a88eb14fa01bc03e82331fda0e7c7e483291bee002409482bd0bbd00d6021800f000a012c053824500d21bc41b5816700f2083c2198034808f3f940074043800e15d40454007800e003a01dc59b007d001e002800680330e7c00a8fc90f5a163400c401b8572005442888570d5a006c2fa9126806344bc01840058cc60012013c027006100a60148030806f00dc018402f8b6e00c2015cf89006100962bb8030802f43fc01840138e1200c2003c66300fd001600981d30122004c0e991e70cba00ac0188005075a001c02386c50496168c0458d290126005c036802f013e16cc04386df001a164c0324013875a004c01c800d00f2011c2a7824b004a004c00380310042024c0388057013a059c15c8433019a20048a040258d8a001c00980170972022a009c63f047e001c80e8253006217540098185001a197c0238133011a06b402182770092174c7f6803b208a137c0454013808e34a411f86f10b06004c17280250269001e0038031011601340b6822b0121000e1f88002805318fc014403b8076023a022c0150ea9010e1d680de80771a8c031402d802a091a014c02d005100ce372886110be20fc39b85e90de900c652080b300a9009638a802480574e3c7b79066804f0e7c43088670f561cec53283c104060adc7c3401990b2219c761401780f614bc0134003804e000a00ac00f06fa0db404d800725f20242005c0330d92002a009c2fb0115003e00a8061001a003c00b807f0096004c34b86c90d8e02a4037805b0ab63ebc42f8ec71fa201c418a80450b3e125402b842f0bf5005e00b80a92686005403a4017802a003c03080750e56015436284e7000a1b7c03780810e5602bc02b800d00aa014c1cb810b00e21b0c24d8559065a01e425b84330a7e01747ca803f01ae016c32b83b1015e18fc361839705ae015400680570936156427386ef0dd600fc2ce80d700b61b2c91f80590482080c00b84750f523a4c2d68e8a801f005400786c5016201547cb8019000a1b6200cc0150afa01d2007c06101420054037801500960064007802b0d2e1b1c02d803101620152018c031109a00d622b80568063176c018402b802a0034025806107360b5c00c86bb0ab61c2c43087ab001e004c02a802b0936015c36d8aa3065a00fc53282030592016c2ed8c9b08ad00ae16b839b0d76) (q (ReplayFast.packedGroup 4 0x174017842f2282013c0344005800a000c03880f50022001c0258001001a01e40378555065e0b4ca05824b0756009a003c001000e003a002c00f00060004002804b000f00c40724005800a000c03c80010e0209143788089004a16042ba82fb0a5600a40714005800601e437482450de20004015804b0112003406985550042005c01286bb096e00fc02b84332802218442f8f572282059c984804100dd000e001800d000a0822001c039001e091400686f10002000c0128097141d000e00180010a823d2c42f80150e6e21442a28a3d002e287a002c00d012e27a400186bd073e0014072800f0de2005404b80011376002c36480110d6200f400c82d3056e080c0098a3f286e01140198a3d096200dc4a0400584a600e2001c0e50002003c01880a48003003c07283ab000e010c001806900f212dc00780050096029c80e8011003e218435d86e70002015c219884d041e016c0b3808d05a2017c01d4007801e0014001804b014e1bc422b40038002003c0028003015600744e385431456006c7ca8a568007010c0078005002a40740088bf1109e008c51c86b10dca00040038a45096e27d464b87468003000c023836d00120394021800f000a1bc49698167000240740088bf10046213c51c8a450ff60c6422b91410866286a000c043001e) (ReplayFast.packedGroup 1 0x72800f000601e4001800d000a0b7496983ab02ce01bc78f8003000e012c2aa86f100020e7c432853f0e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31080 : (runProg 6 (evenMask 217) (s31080,get4 s31080 0) p31080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h116 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z916,(R (R Z4820 u14 14) u78 78),Z916,Z916⟩,⟨Z1808,Z6402,Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R Z7576 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4007 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,Z5020,Z1121,Z1121⟩,⟨Z2018,(R Z6650 u64 64),Z2018,Z2018⟩,⟨(R Z2910 u116 116),(R Z7758 u64 64),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R Z5717 u109 109),Z1317,Z1317⟩,⟨Z2221,Z6920,Z2221,Z2221⟩,Z3211⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4688,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1518,Z6062,Z1518,Z1518⟩,⟨(R (R Z2448 u109 109) u112 112),Z7177,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6462,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7654,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4026 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1167 87),(R Z5150 u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2052 u38 38),Z6731,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2940 121),Z7803,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z490,(R Z4390 u109 109),Z490,Z490⟩,⟨Z1349,Z5782,Z1349,Z1349⟩,⟨Z2264,(R Z6981 u64 64),Z2264,Z2264⟩,Z3260⟩,⟨⟨Z721,(R (R (R Z4743 u14 14) u78 78) u109 109),Z721,Z721⟩,⟨(R u32 Z1563 32),Z6134,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7241,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4879 u14 14) u78 78) u109 109),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u102 Z1951 102),Z6522,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,(R Z7685 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z316,(R Z4062 u91 91),Z316,Z316⟩,⟨(R u87 Z1209 87),(R Z5398 u112 112),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 Z2125 121),Z6829,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z543 u91 91),Z4566,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,Z5856,Z1447,Z1447⟩,⟨(R u46 Z2351 46),Z7043,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3352⟩,⟨⟨(R Z756 u80 80),(R (R Z4763 u14 14) u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6206,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7290 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1100,(R (R Z4900 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1985,Z6574,Z1985,Z1985⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7720,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4174,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1271 121),(R Z5498 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u122 122),Z6892,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨(R u68 Z586 68),(R Z4642 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,Z5994,Z1485,Z1485⟩,⟨Z2411,(R Z7117 u64 64),Z2411,Z2411⟩,Z3413⟩,⟨⟨Z885,(R (R (R Z4799 u14 14) u78 78) u91 91),Z885,Z885⟩,⟨(R u102 Z1749 102),Z6282,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2678,Z7501,Z2678,Z2678⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u23 23),(R (R Z4825 u14 14) u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1816,Z6414,Z1816,Z1816⟩,⟨(R u117 Z2741 117),(R Z7587 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4011 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,(R Z5040 u112 112),Z1126,Z1126⟩,⟨Z2024,(R Z6666 u116 116),Z2024,Z2024⟩,⟨(R u57 Z2918 57),(R (R Z7768 u64 64) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4314 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R (R Z5725 u109 109) u112 112),Z1325,Z1325⟩,⟨Z2228,Z6926,Z2228,Z2228⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z707 16),Z4702,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1544,Z6082,Z1544,Z1544⟩,⟨(R u46 Z2455 46),Z7185,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R Z4866 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6482,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z7659 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4031 u14 14) u78 78),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1175 87),(R Z5170 u109 109),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2066,Z6742,Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R Z7821 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z503,Z4404,Z503,Z503⟩,⟨Z1364,(R Z5795 u109 109),Z1364,Z1364⟩,⟨Z2270,Z6998,Z2270,Z2270⟩,Z3292⟩,⟨⟨Z744,(R (R Z4747 u14 14) u78 78),Z744,Z744⟩,⟨Z1572,Z6150,Z1572,Z1572⟩,⟨Z2560,(R Z7246 u116 116),Z2560,Z2560⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z1966 102),Z6534,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2817 53),Z7691,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u87 Z323 87),Z4098,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1218 87),Z5414,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u46 Z2143 46),(R Z6837 u116 116),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z548 4),Z4586,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1461,Z5868,Z1461,Z1461⟩,⟨(R u46 (R (R Z2372 u14 14) u38 38) 46),Z7084,(R u46 (R (R Z2372 u14 14) u38 38) 46),(R u46 (R (R Z2372 u14 14) u38 38) 46)⟩,Z3359⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u65 Z1692 65),(R Z6226 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z7333,Z2634,Z2634⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3976 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z4919,Z1105,Z1105⟩,⟨Z2001,(R Z6594 u116 116),Z2001,Z2001⟩,⟨(R Z2880 u64 64),(R Z7731 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4188,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,(R Z5544 u112 112),Z1288,Z1288⟩,⟨Z2194,Z6903,Z2194,Z2194⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z615,(R Z4651 u112 112),Z615,Z615⟩,⟨Z1498,Z6010,Z1498,Z1498⟩,⟨Z2415,Z7131,Z2415,Z2415⟩,Z3420⟩,⟨⟨Z891,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z891,Z891⟩,⟨Z1770,Z6354,Z1770,Z1770⟩,⟨(R u53 Z2722 53),Z7514,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z956 87),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7640,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4016 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1157 87),Z5074,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2028,(R Z6686 u64 64),Z2028,Z2028⟩,⟨(R u57 Z2927 57),Z7784,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4338 u91 91) u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u122 122),(R Z5736 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2235,Z6948,Z2235,Z2235⟩,Z3243⟩,⟨⟨(R u16 Z711 16),Z4730,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6100 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u16 Z2463 16),(R Z7213 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z4870 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1883 53),(R Z6491 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7670,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u102 Z270 102),(R (R Z4041 u14 14) u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u87 Z1179 87),Z5182,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z7840 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z515,Z4418,Z515,Z515⟩,⟨Z1396,(R (R Z5821 u109 109) u112 112),Z1396,Z1396⟩,⟨(R u124 Z2282 124),Z7006,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3317⟩,⟨⟨Z748,(R (R (R Z4753 u14 14) u78 78) u91 91),Z748,Z748⟩,⟨(R u87 Z1599 87),Z6170,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2576,Z7254,Z2576,Z2576⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4889 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1973 102),Z6546,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2834 117),Z7699,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4130 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R Z5462 u91 91),Z1235,Z1235⟩,⟨Z2151,Z6869,Z2151,Z2151⟩,(R u124 Z3084 124)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4594 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨Z2402,(R Z7093 u116 116),Z2402,Z2402⟩,Z3376⟩,⟨⟨(R u65 Z840 65),(R (R Z4790 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6246,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7361 u64 64),Z2659,Z2659⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3980 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R Z4961 u91 91),Z1113,Z1113⟩,⟨Z2007,Z6618,Z2007,Z2007⟩,⟨(R Z2885 u64 64),Z7742,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z387,Z4272,Z387,Z387⟩,⟨Z1302,(R Z5566 u112 112),Z1302,Z1302⟩,⟨Z2207,Z6907,Z2207,Z2207⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z621 u14 14),(R Z4659 u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1502 32),(R Z6028 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2420,Z7142,Z2420,Z2420⟩,Z3427⟩,⟨⟨Z901,(R (R (R Z4809 u14 14) u78 78) u91 91),Z901,Z901⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z7529 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z4857 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z6448 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z7646,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1163 87),Z5109,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2036,(R (R Z6710 u64 64) u116 116),Z2036,Z2036⟩,⟨(R u121 Z2936 121),(R Z7795 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z476,(R Z4354 u91 91),Z476,Z476⟩,⟨(R Z1340 u122 122),(R Z5762 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2241,(R Z6970 u64 64),Z2241,Z2241⟩,Z3247⟩,⟨⟨(R u16 Z715 16),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1556 32),Z6118,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u16 Z2472 16),Z7232,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3832,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4875 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6502,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2786 117),(R Z7676 u116 116),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z303,(R (R Z4045 u14 14) u78 78),Z303,Z303⟩,⟨(R u32 Z1197 32),Z5339,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2112 121),Z6818,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z526,Z4534,Z526,Z526⟩,⟨(R Z1418 u60 60),(R Z5838 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2302 46),(R (R Z7036 u64 64) u116 116),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3337⟩,⟨⟨(R Z752 u80 80),(R (R Z4759 u14 14) u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6190,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2582,Z7262,Z2582,Z2582⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3879,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R (R Z4894 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1977,(R Z6564 u116 116),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7706,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4158 u109 109),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1253 57),(R Z5479 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2166,Z6888,Z2166,Z2166⟩,(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4626 u109 109),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1476,Z5978,Z1476,Z1476⟩,⟨Z2406,Z7111,Z2406,Z2406⟩,Z3385⟩,⟨⟨(R u65 Z854 65),(R (R Z4794 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),Z6262,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,Z7389,Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z5004 u109 109),Z1117,Z1117⟩,⟨Z2011,Z6630,Z2011,Z2011⟩,⟨(R Z2906 u116 116),(R Z7753 u64 64),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4290,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,Z5575,Z1311,Z1311⟩,⟨Z2216,Z6911,Z2216,Z2216⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z639,Z4674,Z639,Z639⟩,⟨Z1509,Z6046,Z1509,Z1509⟩,⟨Z2444,Z7164,Z2444,Z2444⟩,Z3443⟩,⟨⟨Z911,(R (R Z4816 u14 14) u78 78),Z911,Z911⟩,⟨Z1799,Z6390,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z7540,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4821 u14 14) u78 78),Z917,Z917⟩,⟨Z1813,Z6406,Z1813,Z1813⟩,⟨(R u117 Z2738 117),(R Z7577 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4008 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R (R Z5029 u109 109) u112 112),Z1123,Z1123⟩,⟨Z2020,(R Z6652 u64 64),Z2020,Z2020⟩,⟨(R Z2911 u116 116),Z7760,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,(R Z5718 u112 112),Z1319,Z1319⟩,⟨Z2222,Z6921,Z2222,Z2222⟩,Z3230⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4690,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1531,Z6070,Z1531,Z1531⟩,⟨(R (R Z2449 u109 109) u112 112),Z7179,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z4862 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6466,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7655,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,(R (R Z4027 u14 14) u78 78),Z225,Z225⟩,⟨(R u87 Z1169 87),Z5155,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2056 u38 38),Z6735,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2941 121),(R Z7806 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4398,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1358,Z5788,Z1358,Z1358⟩,⟨(R Z2266 u60 60),Z6989,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3261⟩,⟨⟨Z723,(R (R (R Z4744 u14 14) u78 78) u112 112),Z723,Z723⟩,⟨Z1565,Z6138,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7242,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3840,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1954 102),(R Z6526 u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2807 53),(R Z7686 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u87 Z317 87),Z4066,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1211 87),(R Z5401 u112 112),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2131 u109 109),Z6830,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z544 u91 91),Z4567,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1450,Z5859,Z1450,Z1450⟩,⟨(R u46 Z2354 46),Z7044,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3353⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4764 u14 14) u78 78),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1659,Z6210,Z1659,Z1659⟩,⟨(R Z2611 u122 122),(R (R Z7292 u64 64) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1102,(R (R Z4903 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1986,Z6578,Z1986,Z1986⟩,⟨Z2859,(R Z7721 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),Z4182,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5501 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6895,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3105⟩,⟨⟨(R u68 Z587 68),(R Z4646 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,Z5998,Z1495,Z1495⟩,⟨Z2412,Z7122,Z2412,Z2412⟩,Z3415⟩,⟨⟨Z887,(R (R (R Z4802 u14 14) u78 78) u91 91),Z887,Z887⟩,⟨(R u102 Z1755 102),(R Z6286 u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2690 u60 60),Z7502,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u23 23),(R (R Z4849 u14 14) u78 78),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,⟨(R u117 Z2742 117),(R Z7596 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4012 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R Z5041 u112 112),Z1127,Z1127⟩,⟨Z2025,(R Z6670 u64 64),Z2025,Z2025⟩,⟨(R u57 Z2920 57),Z7770,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4326 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5730 u109 109),Z1326,Z1326⟩,⟨Z2230,Z6929,Z2230,Z2230⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z708 16),Z4704,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6090,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2456 46),(R Z7186 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z4867 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z6486 u116 116),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),Z7661,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z4032 u14 14) u78 78),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1176 87),(R Z5176 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u102 Z2068 102),Z6745,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7834,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z505,Z4406,Z505,Z505⟩,⟨Z1367,(R Z5800 u112 112),Z1367,Z1367⟩,⟨(R u124 Z2271 124),(R Z7000 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3295 124)⟩,⟨⟨Z745,(R (R Z4749 u14 14) u78 78),Z745,Z745⟩,⟨(R u87 Z1593 87),Z6158,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2571,(R Z7247 u64 64),Z2571,Z2571⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z4885 u14 14) u78 78) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u102 Z1969 102),Z6538,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2818 53),Z7694,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u87 Z327 87),Z4102,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1221,Z5417,Z1221,Z1221⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,(R u121 Z3036 121)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4588,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1464,Z5871,Z1464,Z1464⟩,⟨(R u46 (R (R Z2373 u14 14) u38 38) 46),Z7085,(R u46 (R (R Z2373 u14 14) u38 38) 46),(R u46 (R (R Z2373 u14 14) u38 38) 46)⟩,Z3372⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4785 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u65 Z1694 65),(R Z6230 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7340,Z2635,Z2635⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3977 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,Z4920,Z1107,Z1107⟩,⟨Z2002,Z6602,Z2002,Z2002⟩,⟨(R Z2881 u64 64),Z7734,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4254 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1290,Z5550,Z1290,Z1290⟩,⟨Z2196,Z6904,Z2196,Z2196⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z618,(R Z4652 u112 112),Z618,Z618⟩,⟨Z1499,Z6018,Z1499,Z1499⟩,⟨Z2416,Z7132,Z2416,Z2416⟩,Z3422⟩,⟨⟨Z895,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z895,Z895⟩,⟨Z1773,Z6358,Z1773,Z1773⟩,⟨(R u53 Z2723 53),Z7516,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R (R Z4853 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z6438,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7641 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1158 87),Z5087,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2029,(R Z6702 u116 116),Z2029,Z2029⟩,⟨(R u57 Z2928 57),(R Z7785 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4342 u91 91) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1337 u122 122),(R Z5737 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2236,Z6956,Z2236,Z2236⟩,Z3244⟩,⟨⟨(R u16 Z712 16),Z4732,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6102,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2465 46),Z7220,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4871 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z6492 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),(R Z7672 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4042 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u87 Z1180 87),Z5186,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2086 57),Z6803,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R Z7841 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z517,Z4420,Z517,Z517⟩,⟨(R u32 Z1399 32),(R (R Z5822 u109 109) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2284 124),(R Z7021 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3319⟩,⟨⟨Z749,(R (R Z4754 u14 14) u78 78),Z749,Z749⟩,⟨(R (R Z1602 u91 91) u96 96),Z6178,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2577,(R Z7256 u64 64),Z2577,Z2577⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R Z4890 u14 14) u78 78),Z1076,Z1076⟩,⟨(R (R u102 Z1974 102) u110 110),Z6550,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2835 117),Z7702,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4134,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u57 Z1239 57),(R (R Z5465 u91 91) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),Z6875,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z560 4),Z4606,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z5962,Z1472,Z1472⟩,⟨Z2403,Z7107,Z2403,Z2403⟩,Z3380⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6250,Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z7367,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3986 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z4972 u112 112),Z1114,Z1114⟩,⟨Z2008,(R Z6622 u116 116),Z2008,Z2008⟩,⟨Z2893,Z7743,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R Z5570 u112 112),Z1305,Z1305⟩,⟨Z2210,Z6908,Z2210,Z2210⟩,Z3158⟩,⟨⟨(R Z622 u14 14),(R Z4669 u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1504 32),Z6030,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2421,(R Z7150 u116 116),Z2421,Z2421⟩,Z3428⟩,⟨⟨Z903,(R (R (R Z4811 u14 14) u78 78) u91 91),Z903,Z903⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z7530 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z4858 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6450,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7649,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1164 87),Z5113,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2038,(R (R Z6712 u64 64) u116 116),Z2038,Z2038⟩,⟨(R u121 Z2937 121),(R (R Z7796 u64 64) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z482,(R Z4362 u91 91),Z482,Z482⟩,⟨Z1344,(R Z5768 u112 112),Z1344,Z1344⟩,⟨Z2242,Z6971,Z2242,Z2242⟩,Z3256⟩,⟨⟨Z716,(R (R Z4737 u14 14) u78 78),Z716,Z716⟩,⟨(R u32 Z1557 32),Z6122,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2507,Z7235,Z2507,Z2507⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6506,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7677 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z4046 u14 14) u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u32 Z1200 32),Z5368,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2117 121),Z6823,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z532,Z4546,Z532,Z532⟩,⟨(R u124 Z1435 124),(R Z5842 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2304 46),Z7037,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3339⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4760 u14 14) u78 78) u109 109),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6194,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2583,Z7280,Z2583,Z2583⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3880,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R (R Z4896 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1979,(R Z6566 u64 64),Z1979,Z1979⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7710 u116 116),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4162 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),(R Z5480 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,(R u124 (R (R Z3100 u116 116) u122 122) 124)⟩,⟨⟨(R u68 Z574 68),(R Z4628 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1478,Z5982,Z1478,Z1478⟩,⟨Z2407,Z7112,Z2407,Z2407⟩,Z3386⟩,⟨⟨Z859,(R (R Z4795 u14 14) u78 78),Z859,Z859⟩,⟨(R Z1738 u38 38),Z6266,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2667,(R Z7395 u116 116),Z2667,Z2667⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R Z5005 u112 112),Z1118,Z1118⟩,⟨Z2012,Z6634,Z2012,Z2012⟩,⟨(R Z2907 u116 116),Z7754,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4292,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,Z5576,Z1313,Z1313⟩,⟨Z2217,Z6912,Z2217,Z2217⟩,(R Z3206 u122 122)⟩,⟨⟨(R Z646 u78 78),Z4676,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1511 32),Z6050,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2445,(R Z7170 u116 116),Z2445,Z2445⟩,Z3445⟩,⟨⟨Z913,(R (R Z4817 u14 14) u78 78),Z913,Z913⟩,⟨Z1802,(R Z6394 u116 116),Z1802,Z1802⟩,⟨(R u53 Z2734 53),Z7541,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R (R Z4822 u14 14) u78 78),Z926,Z926⟩,⟨Z1814,Z6410,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z7578,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z175,(R (R Z4009 u14 14) u78 78),Z175,Z175⟩,⟨Z1124,(R Z5030 u109 109),Z1124,Z1124⟩,⟨Z2021,Z6654,Z2021,Z2021⟩,⟨(R u57 Z2914 57),(R Z7762 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4311,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,Z5719,Z1320,Z1320⟩,⟨Z2224,Z6923,Z2224,Z2224⟩,Z3231⟩,⟨⟨Z705,Z4691,Z705,Z705⟩,⟨Z1533,Z6074,Z1533,Z1533⟩,⟨(R (R Z2450 u109 109) u112 112),Z7180,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R Z4863 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6470,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7657,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R (R Z4028 u14 14) u78 78),Z228,Z228⟩,⟨(R u87 Z1172 87),Z5156,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u102 Z2059 102),Z6736,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2942 121),(R Z7810 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4400,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1361,(R (R Z5789 u109 109) u112 112),Z1361,Z1361⟩,⟨(R Z2267 u60 60),(R Z6990 u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3263⟩,⟨⟨Z742,(R (R Z4745 u14 14) u78 78),Z742,Z742⟩,⟨Z1566,Z6142,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7243,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1957 102),(R Z6530 u64 64),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2808 53),(R (R Z7687 u64 64) u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u87 Z321 87),(R Z4090 u109 109),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u87 Z1212 87),Z5407,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R Z545 u91 91),Z4574,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1455,Z5862,Z1455,Z1455⟩,⟨(R u46 Z2360 46),Z7050,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3355⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4766 u14 14) u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u1 Z1663 1),Z6214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7331 u64 64),Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,Z4907,Z1103,Z1103⟩,⟨Z1995,Z6582,Z1995,Z1995⟩,⟨Z2872,Z7724,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z366 68),Z4184,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z5502 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6898,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),(R Z4648 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,Z6002,Z1496,Z1496⟩,⟨Z2413,(R Z7126 u116 116),Z2413,Z2413⟩,Z3417⟩,⟨⟨Z888,(R (R (R Z4803 u14 14) u78 78) u91 91),Z888,Z888⟩,⟨Z1762,(R Z6290 u64 64),Z1762,Z1762⟩,⟨(R Z2692 u60 60),(R Z7510 u116 116),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z944 87),(R (R Z4850 u14 14) u78 78),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7633,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4013 u14 14) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1128,Z5042,Z1128,Z1128⟩,⟨Z2026,Z6678,Z2026,Z2026⟩,⟨(R u57 Z2921 57),(R Z7775 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R Z4330 u91 91),Z436,Z436⟩,⟨Z1328,(R Z5731 u109 109),Z1328,Z1328⟩,⟨Z2233,(R Z6930 u116 116),Z2233,Z2233⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z709 16),Z4708,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R Z1548 u96 96),(R Z6094 u116 116),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 (R u16 Z2458 16) 46),(R Z7187 u64 64),(R u46 (R u16 Z2458 16) 46),(R u46 (R u16 Z2458 16) 46)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z6489 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),(R Z7665 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u102 Z258 102),(R (R Z4035 u14 14) u78 78),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u87 Z1177 87),(R Z5177 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z2072 102),Z6750,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2951 57),(R Z7835 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4414,Z512,Z512⟩,⟨Z1394,(R Z5801 u112 112),Z1394,Z1394⟩,⟨(R u124 Z2276 124),Z7003,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3301 124)⟩,⟨⟨Z746,(R (R Z4750 u14 14) u78 78),Z746,Z746⟩,⟨(R u87 Z1594 87),(R Z6162 u116 116),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2574,Z7248,Z2574,Z2574⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6542,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2820 53),(R Z7695 u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z329,Z4114,Z329,Z329⟩,⟨Z1224,(R (R Z5424 u91 91) u112 112),Z1224,Z1224⟩,⟨(R u46 Z2147 46),Z6842,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z554 4),(R Z4590 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,(R Z5947 u116 116),Z1469,Z1469⟩,⟨(R u46 (R (R Z2374 u14 14) u38 38) 46),Z7087,(R u46 (R (R Z2374 u14 14) u38 38) 46),(R u46 (R (R Z2374 u14 14) u38 38) 46)⟩,Z3373⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z4788 u14 14) u78 78),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u65 Z1698 65),Z6238,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R Z7342 u64 64),Z2639,Z2639⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3978 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,Z4951,Z1108,Z1108⟩,⟨Z2003,Z6606,Z2003,Z2003⟩,⟨(R Z2883 u64 64),Z7735,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4256 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R Z5552 u112 112),Z1299,Z1299⟩,⟨Z2198,Z6905,Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z619,(R Z4655 u112 112),Z619,Z619⟩,⟨Z1500,(R Z6022 u116 116),Z1500,Z1500⟩,⟨Z2417,(R Z7135 u116 116),Z2417,Z2417⟩,Z3424⟩,⟨⟨Z897,(R (R (R Z4807 u14 14) u78 78) u91 91),Z897,Z897⟩,⟨Z1779,Z6362,Z1779,Z1779⟩,⟨(R u53 Z2724 53),(R Z7520 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,(R (R Z4854 u14 14) u78 78),Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z6442 u116 116),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z7642 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1160 87),(R Z5101 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2030,(R Z6706 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2929 57),Z7788,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4346 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1338 u122 122),Z5746,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2238,(R Z6957 u116 116),Z2238,Z2238⟩,Z3245⟩,⟨⟨(R u16 Z713 16),(R (R Z4733 u14 14) u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨(R u46 (R u16 Z2467 16) 46),Z7228,(R u46 (R u16 Z2467 16) 46),(R u46 (R u16 Z2467 16) 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z4872 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),Z6494,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2784 117),Z7673,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R (R Z4043 u14 14) u78 78),Z281,Z281⟩,⟨(R u87 Z1181 87),Z5192,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2089 57),(R Z6804 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),(R Z7847 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z518,(R Z4522 u109 109),Z518,Z518⟩,⟨(R u32 Z1400 32),(R Z5823 u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2290 u112 112),Z7022,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3321⟩,⟨⟨Z750,(R (R Z4757 u14 14) u78 78),Z750,Z750⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6182,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2580,Z7259,Z2580,Z2580⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R Z4892 u14 14) u78 78),Z1087,Z1087⟩,⟨(R (R u102 Z1975 102) u110 110),Z6558,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7703 u116 116),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4136,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5472 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2155 46),Z6884,(R u46 Z2155 46),(R u46 Z2155 46)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z561 4),Z4614,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z5966,Z1473,Z1473⟩,⟨Z2404,Z7108,Z2404,Z2404⟩,Z3382⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z7385,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3988 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z4977,Z1115,Z1115⟩,⟨Z2009,(R Z6626 u64 64),Z2009,Z2009⟩,⟨Z2899,(R Z7747 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z392 1),(R Z4282 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1309,(R Z5571 u112 112),Z1309,Z1309⟩,⟨Z2212,Z6909,Z2212,Z2212⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z623 u14 14),(R Z4670 u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1505,Z6034,Z1505,Z1505⟩,⟨Z2423,Z7160,Z2423,Z2423⟩,Z3430⟩,⟨⟨Z905,(R (R (R Z4812 u14 14) u78 78) u91 91),Z905,Z905⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z7536,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R Z4859 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6454,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z7650 u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1165 87),Z5114,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2047,Z6719,Z2047,Z2047⟩,⟨(R u121 Z2938 121),Z7797,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4366 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1346,(R Z5773 u112 112),Z1346,Z1346⟩,⟨Z2243,Z6972,Z2243,Z2243⟩,Z3258⟩,⟨⟨Z717,(R (R Z4740 u14 14) u78 78),Z717,Z717⟩,⟨(R u32 Z1559 32),Z6126,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),Z6510,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),Z7679,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z306 u23 23),(R (R Z4047 u14 14) u78 78),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u32 Z1202 32),Z5371,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2119 121),Z6826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z540 u91 91),(R Z4558 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u124 Z1436 124),(R Z5849 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2321,Z7039,Z2321,Z2321⟩,Z3341⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4761 u14 14) u78 78) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6198,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7281 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1097,(R (R Z4897 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1982,(R Z6568 u64 64),Z1982,Z1982⟩,⟨(R u117 Z2846 117),Z7713,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4166,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6890,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u68 Z580 68),(R Z4630 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z5986,Z1479,Z1479⟩,⟨Z2408,Z7115,Z2408,Z2408⟩,Z3390⟩,⟨⟨Z864,(R (R Z4797 u14 14) u78 78),Z864,Z864⟩,⟨(R u102 Z1743 102),Z6270,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2670,(R Z7396 u64 64),Z2670,Z2670⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3994 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R Z5013 u109 109),Z1119,Z1119⟩,⟨Z2013,Z6642,Z2013,Z2013⟩,⟨(R Z2908 u116 116),Z7756,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,Z5583,Z1315,Z1315⟩,⟨Z2219,Z6914,Z2219,Z2219⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4678,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1513 32),Z6054,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2446,(R Z7171 u64 64),Z2446,Z2446⟩,Z3469⟩,⟨⟨Z914,(R (R (R Z4818 u14 14) u78 78) u109 109),Z914,Z914⟩,⟨Z1803,(R Z6398 u64 64),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R Z7555 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u23 23),(R (R Z4824 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1815,Z6412,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z7586 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4010 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R Z5036 u112 112),Z1125,Z1125⟩,⟨Z2023,Z6662,Z2023,Z2023⟩,⟨(R u57 Z2917 57),(R Z7767 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4312,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5724,Z1322,Z1322⟩,⟨Z2225,Z6924,Z2225,Z2225⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z706 16),Z4692,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1535,Z6078,Z1535,Z1535⟩,⟨(R (R Z2451 u109 109) u112 112),Z7182,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R Z4864 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6474,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z7658 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4030 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1174 87),(R (R Z5165 u109 109) u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u102 Z2060 102),Z6737,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z2943 121),(R Z7815 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,Z4402,Z493,Z493⟩,⟨Z1363,(R Z5794 u109 109),Z1363,Z1363⟩,⟨(R Z2268 u60 60),Z6995,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3291 124)⟩,⟨⟨Z743,(R (R Z4746 u14 14) u78 78),Z743,Z743⟩,⟨Z1569,Z6146,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7245,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u117 Z1059 117),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1963 102),(R Z6532 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2809 53),Z7688,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z322,(R Z4094 u112 112),Z322,Z322⟩,⟨(R u87 Z1215 87),Z5411,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u46 Z2141 46),Z6836,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z546,Z4582,Z546,Z546⟩,⟨Z1459,Z5865,Z1459,Z1459⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z7056,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,Z3357⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4767 u14 14) u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u65 Z1689 65),Z6222,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7332,Z2623,Z2623⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R Z4914 u112 112),Z1104,Z1104⟩,⟨Z1998,Z6590,Z1998,Z1998⟩,⟨Z2878,(R Z7730 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4186,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),(R Z5508 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,Z6901,Z2189,Z2189⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z599,(R Z4650 u112 112),Z599,Z599⟩,⟨Z1497,Z6006,Z1497,Z1497⟩,⟨Z2414,Z7129,Z2414,Z2414⟩,Z3418⟩,⟨⟨Z890,(R (R (R Z4804 u14 14) u78 78) u91 91),Z890,Z890⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7511 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1822 4),Z6426,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7637,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4015 u14 14) u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1156 87),Z5046,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2027,(R Z6682 u116 116),Z2027,Z2027⟩,⟨(R u57 Z2922 57),Z7782,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4334 u91 91),Z440,Z440⟩,⟨Z1331,(R Z5734 u112 112),Z1331,Z1331⟩,⟨Z2234,(R Z6931 u64 64),Z2234,Z2234⟩,Z3237⟩,⟨⟨(R u16 Z710 16),Z4714,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6098 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u16 Z2461 16),Z7204,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z6490 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z7666 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u102 Z264 102),(R (R Z4036 u14 14) u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u87 Z1178 87),Z5181,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2081 u112 112),Z6752,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2952 57),(R Z7836 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z514,Z4416,Z514,Z514⟩,⟨(R u32 Z1395 32),Z5816,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2278 124),Z7004,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z747,(R (R Z4752 u14 14) u78 78),Z747,Z747⟩,⟨Z1595,(R Z6166 u64 64),Z1595,Z1595⟩,⟨Z2575,Z7251,Z2575,Z2575⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6544,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2833 117),(R Z7696 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,⟨(R Z1234 u96 96),(R Z5429 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2149 46),(R Z6847 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z555 4),(R Z4592 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨Z2401,Z7089,Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u1 Z814 1),(R (R Z4789 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7353,Z2658,Z2658⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3979 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,(R (R Z4959 u91 91) u112 112),Z1110,Z1110⟩,⟨Z2004,Z6610,Z2004,Z2004⟩,⟨(R Z2884 u64 64),(R Z7740 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z384 u80 80),Z4260,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1300,(R (R Z5559 u109 109) u112 112),Z1300,Z1300⟩,⟨Z2200,Z6906,Z2200,Z2200⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z620 u14 14),(R Z4658 u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1501 32),(R Z6026 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2418,(R Z7136 u64 64),Z2418,Z2418⟩,Z3425⟩,⟨⟨Z899,(R (R (R Z4808 u14 14) u78 78) u91 91),Z899,Z899⟩,⟨Z1782,Z6366,Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z7525,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z4855 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z6446 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7643,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1161 87),(R Z5108 u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2035,(R (R Z6709 u64 64) u116 116),Z2035,Z2035⟩,⟨(R u121 Z2935 121),(R Z7789 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z470,(R Z4350 u91 91),Z470,Z470⟩,⟨(R Z1339 u122 122),(R (R Z5761 u109 109) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2239,Z6959,Z2239,Z2239⟩,Z3246⟩,⟨⟨(R u16 Z714 16),(R (R Z4735 u14 14) u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1554 32),Z6114,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R u16 Z2469 16) 46),Z7230,(R u46 (R u16 Z2469 16) 46),(R u46 (R u16 Z2469 16) 46)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3831,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1018 u116 116),(R (R Z4874 u14 14) u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6498,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7675,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z302 u23 23),(R (R Z4044 u14 14) u78 78),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1182,(R Z5333 u112 112),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6805 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2956 57),(R (R Z7852 u64 64) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z523,Z4530,Z523,Z523⟩,⟨(R u32 Z1405 32),(R Z5837 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u46 Z2299 46),(R Z7030 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3331⟩,⟨⟨Z751,(R (R Z4758 u14 14) u78 78),Z751,Z751⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6186,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2581,Z7260,Z2581,Z2581⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z4893 u14 14) u78 78),Z1088,Z1088⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6562 u116 116),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2843 117),(R Z7704 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4150,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R Z5476 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6885,Z2164,Z2164⟩,(R u124 Z3097 124)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4622 u109 109) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1474,Z5974,Z1474,Z1474⟩,⟨Z2405,Z7110,Z2405,Z2405⟩,Z3384⟩,⟨⟨(R u65 Z851 65),(R (R Z4793 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u38 38),Z6258,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2662 u116 116),(R Z7387 u64 64),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z4978,Z1116,Z1116⟩,⟨Z2010,(R Z6628 u64 64),Z2010,Z2010⟩,⟨Z2905,Z7748,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z396 1),(R Z4286 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1310,Z5572,Z1310,Z1310⟩,⟨Z2215,Z6910,Z2215,Z2215⟩,Z3199⟩,⟨⟨Z637,(R Z4672 u112 112),Z637,Z637⟩,⟨Z1507,Z6038,Z1507,Z1507⟩,⟨Z2425,(R Z7161 u116 116),Z2425,Z2425⟩,Z3441⟩,⟨⟨Z908,(R (R Z4815 u14 14) u78 78),Z908,Z908⟩,⟨Z1790,Z6382,Z1790,Z1790⟩,⟨(R u53 Z2731 53),(R Z7538 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6458,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z7651 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1166 87),(R Z5149 u109 109),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,⟨(R u121 Z2939 121),(R Z7801 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4382,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1347,Z5778,Z1347,Z1347⟩,⟨Z2247,Z6976,Z2247,Z2247⟩,Z3259⟩,⟨⟨Z720,(R (R Z4741 u14 14) u78 78),Z720,Z720⟩,⟨(R u32 Z1560 32),Z6130,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),Z6514,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7681 u64 64),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u87 Z315 87),(R (R Z4048 u14 14) u78 78),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R Z1205 u23 23),Z5381,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2123 121),(R Z6828 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z541,(R Z4562 u112 112),Z541,Z541⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5852 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u46 Z2349 46),Z7042,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3351⟩,⟨⟨(R Z755 u80 80),(R (R Z4762 u14 14) u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6202,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7282 u64 64),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R (R Z4899 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1984,Z6570,Z1984,Z1984⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7715,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4170,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1270 121),(R Z5494 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6891,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨⟨(R u68 Z581 68),(R Z4634 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,Z5990,Z1481,Z1481⟩,⟨Z2409,(R Z7116 u116 116),Z2409,Z2409⟩,Z3412⟩,⟨⟨Z882,(R (R Z4798 u14 14) u78 78),Z882,Z882⟩,⟨(R u102 Z1744 102),Z6274,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2672,(R (R Z7397 u64 64) u116 116),Z2672,Z2672⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3996 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R Z5014 u112 112),Z1120,Z1120⟩,⟨Z2014,(R Z6646 u116 116),Z2014,Z2014⟩,⟨Z2909,(R Z7757 u116 116),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z421 65),Z4296,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,Z5586,Z1316,Z1316⟩,⟨Z2220,(R Z6916 u64 64),Z2220,Z2220⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4686,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1515 32),Z6058,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2447,Z7176,Z2447,Z2447⟩,Z3470⟩,⟨⟨Z915,(R (R (R Z4819 u14 14) u78 78) u112 112),Z915,Z915⟩,⟨Z1805,(R Z6400 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z7567,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31080 ok31080)
