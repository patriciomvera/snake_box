import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32922 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1144037459111051360) (lf 13624729795) (lf 13624729795)) (node (lf 64328745918533) (lf 7674593214670058078230) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1646761) (lf 3424615) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 14362214486) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 140752723296278) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 6936768495413189017636) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 1089626) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 1035923578652377134) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229187940496) (lf 140750105829436) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389566549)) (node (node (lf 50031738707979) (lf 8926462042) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 1008908578629353530) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 6493974567954688507918) (lf 119311441764505) (lf 119311441764505)) (lf 3293443))) (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 16912449590) (lf 1368103) (lf 1368103)) (node (lf 954875284611965060) (lf 1022413881831981068) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8781695141208057757862) (lf 1153049058022850582) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 139653010145376) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1022424878290599968) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1153024870511509552) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182836929063844724740) (lf 954849991347306526) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4094074901) (lf 7896125296833490157620) (lf 4094074901) (lf 4094074901)) (node (lf 5704818709) (lf 972891876976427088) (lf 5704818709) (lf 5704818709)) (lf 7986798647)) (node (node (lf 18144022421519) (lf 94568603549726) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 112158239834188) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389353557) (lf 1153035863346249742) (lf 8389353557) (lf 8389353557)) (lf 3326221))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 117661435084876) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 846754801915494414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807456308923179341512744) (lf 8560226083593100328986) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 8264916051025648255006) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 1022413883576811558) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510795824) (lf 1153049059767681072) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 98964972896308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309015) (lf 9298167918430513791028) (lf 4228309015) (lf 4228309015)) (node (lf 12618104419557713788998) (lf 6493974566855176880140) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 14020088513050675347516)) (node (node (lf 105014166282383) (lf 139648580960286) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 963886875201421396) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114521759) (lf 7231862348601457147924) (lf 17114521759) (lf 17114521759)) (lf 3293463))) (node (node (node (lf 598041) (lf 3391835) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 13825409102) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1153024869437767712) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 11678031918) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 783720899202629676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1022435874480783408) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 1153040264614051902) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 954875276826345479) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 117655797940278) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 5534689832924518449166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067247)) (node (node (lf 2214846481) (lf 11677384750) (lf 2214846481) (lf 2214846481)) (node (lf 516157) (lf 1135023662652391508) (lf 516157) (lf 516157)) (node (lf 15101206689) (lf 7010456384819777716246) (lf 15101206689) (lf 15101206689)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 138546787582052) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1153018271696814102) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3178857) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 15033172058) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436448837) (lf 1022413882771505178) (lf 5436448837) (lf 5436448837)) (node (lf 8389501029) (lf 1153049058962374692) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 1106020) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 837765196256067630) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 140754334236734) (lf 6107619411) (lf 6107619411)) (lf 7852433461)) (node (node (lf 10404369013426501148682) (lf 126452763508836) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107771) (lf 9371873843126332932172) (lf 8389107771) (lf 8389107771)) (node (lf 8265118743802991411352) (lf 8560009904213916385294) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 116560715481146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1022424876948422668) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 7674566195271317061658) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270128132100) (lf 3506545) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 16912449636) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 1044959918857977888) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735087) (lf 1153025970023153712) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108257235091) (lf 94566925910060) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996995733) (lf 8486421107193269551156) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704738771141) (lf 140752723837016) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975)) (node (node (lf 34636696870935) (lf 102265185058846) (lf 34636696870935) (lf 34636696870935)) (node (lf 138551150149804) (lf 9298167931624653324364) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389402701) (lf 5903633724897170210836) (lf 8389402701) (lf 8389402701)) (lf 3260687))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 126457528238156) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 1044959917650018318) (lf 5436416071) (lf 5436416071)) (node (lf 128108541313192) (lf 6494001599448057430048) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 8486430102297896402974) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1022424878693253158) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 7969876248729490063420) (lf 958547) (lf 958547))) (node (node (lf 118208171548823) (lf 102263507337270) (lf 118208171548823) (lf 118208171548823)) (node (lf 450613) (lf 1144016568389681206) (lf 450613) (lf 450613)) (node (lf 14564384967) (lf 1153012773467504652) (lf 14564384967) (lf 14564384967)) (lf 9445872513900345131196)) (node (node (lf 10671579287) (lf 112161729380396) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705583) (lf 1035944469373599828) (lf 69823216705583) (lf 69823216705583)) (node (lf 139653010866334) (lf 1153018271562596372) (lf 139653010866334) (lf 139653010866334)) (lf 3244315))) (node (node (node (lf 1253511) (lf 3539291) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 14227816532) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 140752723279892) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1153025968949411872) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 442375) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 954857684640120876) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 140749300523056) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 1153030369411907652) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 8053882934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 5682272792713718054926) (lf 53332287348809) (lf 53332287348809)) (lf 17114718399)) (node (node (lf 88521290481808) (lf 126455514972206) (lf 88521290481808) (lf 88521290481808)) (node (lf 516129) (lf 117655798054998) (lf 516129) (lf 516129)) (node (lf 141302345441441) (lf 8559982887014198624278) (lf 141302345441441) (lf 141302345441441)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3277117) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 14227767350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 138001326563388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 8560145016600784257046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 983130) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315496973) (lf 1022435873004388378) (lf 7315496973) (lf 7315496973)) (node (lf 16980484301) (lf 1153024869840420902) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 917511) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1144009971320422446) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1044959921273897028) (lf 14430134467) (lf 14430134467)) (lf 2023543)) (node (node (lf 86871821664394) (lf 8926462052) (lf 86871821664394) (lf 86871821664394)) (node (lf 4094074925) (lf 954875277900152908) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627771322520) (lf 1153012773601722382) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 12483067962) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 1044959917515800588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 7010555466210603302938) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 774698310208405636) (lf 3252619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 138553901154406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 846766896543399972) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 7969885249331675054128) (lf 16040911023) (lf 16040911023))) (node (node (lf 954846693886673028) (lf 1135001673023848492) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098981675319574692) (lf 7896161325630509187124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098997070630109380) (lf 6493893502061884063756) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1024123)) (node (node (lf 10551816850382935736334) (lf 117658348077086) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228341791) (lf 112158239916108) (lf 4228341791) (lf 4228341791)) (node (lf 15101255887) (lf 5903651739295679725588) (lf 15101255887) (lf 15101255887)) (lf 3227925))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 139651667968076) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 1022401787740766228) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 7231916398394055458848) (lf 909421) (lf 909421))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 1008893184661258270) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 1044959919260631078) (lf 13893165199) (lf 13893165199)) (node (lf 974899) (lf 1153035866433257532) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 8926396470) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 450585) (lf 113257751363638) (lf 450585) (lf 450585)) (node (lf 119311441649815) (lf 7010609501709550452748) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 105014031999119) (lf 11543461932) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866543) (lf 8486511196778003169364) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288929) (lf 8560172037099036901396) (lf 6510288929) (lf 6510288929)) (lf 3211553))) (node (node (node (lf 1253509) (lf 3490145) (lf 1253509) (lf 1253509)) (node (lf 12550774955) (lf 14227996756) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 7674737335355692335136) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 13690830855) (lf 9731956877) (lf 9731956877)) (node (lf 7583703087) (lf 9298167914032467279916) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573321) (lf 882808887701962812) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 1153049061109858372) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 116557158760532) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 1144052852273938486) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 7231799294908138962958) (lf 53332287332377) (lf 53332287332377)) (lf 17249059068)) (node (node (lf 1008894837821472912) (lf 12080037940) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4094042145) (lf 138546787418202) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 7010483406417541988374) (lf 827491) (lf 827491)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 819254) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7822338331541218279556) (lf 1022401787203895308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 7674737329858134196246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3457387) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 126458870415456) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1022413883174158368) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 1153049059096592422) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 1106040) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1144013269854765108) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1044959921408114758) (lf 48933972369477) (lf 48933972369477)) (lf 8523800679)) (node (node (lf 1302559) (lf 1135033558995271782) (lf 1302559) (lf 1302559)) (node (lf 11658900734477227950124) (lf 8486466156383682871372) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6510305365) (lf 1153024868229808142) (lf 6510305365) (lf 6510305365)) (lf 3178765))) (node (node (node (lf 565253) (lf 3408207) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 138550948364346) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 1022405085873045518) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 7969849208440028119066) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 17046683760) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 1022431475628900388) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712428351662) (lf 8560226095687728234544) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 963869282344288308) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098995421161226388) (lf 1153002877862707212) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072827)) (node (node (lf 10805829787) (lf 126454441230366) (lf 10805829787) (lf 10805829787)) (node (lf 8523341879) (lf 1144026463994773580) (lf 8523341879) (lf 8523341879)) (node (lf 15101190303) (lf 7231844334202947633172) (lf 15101190303) (lf 15101190303)) (lf 3162391))) (node (node (node (lf 598023) (lf 3277145) (lf 598023) (lf 598023)) (node (lf 15637749927) (lf 123159127523406) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1022413882368851988) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1153018272367902752) (lf 909355) (lf 909355))) (node (node (lf 7600842271574514024582) (lf 8926461959) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1035914783767707678) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 1022421580829409328) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 7674728344649111994430) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 954865384510095418) (lf 1677910037) (lf 1677910037)) (node (lf 991285) (lf 116555749425206) (lf 991285) (lf 991285)) (node (lf 16577650887) (lf 1153029266142167052) (lf 16577650887) (lf 16577650887)) (lf 1720444884832075838)) (node (node (lf 7010483411371519295630) (lf 11543642156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139650796044462) (lf 1035944470044786772) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272273) (lf 8560262109091584475156) (lf 15101272273) (lf 15101272273)) (lf 3178789))) (node (node (node (lf 1384593) (lf 3424613) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 14362034262) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 1022425977131155478) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 1153035864554209312) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 14228168788) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526761) (lf 1135001672419770412) (lf 97318524526761) (lf 97318524526761)) (node (lf 8265082710607389065360) (lf 972880880249536572) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131109) (lf 1153049061244076102) (lf 8121131109) (lf 8121131109))) (node (node (lf 972865490711134356) (lf 116556286296071) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9224227824150620029098) (lf 8265069188806141919290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297584074776) (lf 7010456380421731205134) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17249042656)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1144052852273938522) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 8560009908611962896406) (lf 1892579) (lf 1892579)) (lf 3522863))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 12080513076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 126451891093604) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1153012774138593302) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 14362280022) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1022405086678351898) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 8560081973902582349860) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027202705) (lf 15033475168) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 95665565122606) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 140754334220348) (lf 1728595) (lf 1728595)) (lf 8389566517)) (node (node (lf 10404224882845061103626) (lf 123154228609120) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548349) (lf 1144016568390189114) (lf 1548349) (lf 1548349)) (node (lf 123709622493385) (lf 7010483402019495477262) (lf 123709622493385) (lf 123709622493385)) (lf 3326211))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 17046683702) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 846753702403866636) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 6493974574551758274586) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812916909) (lf 15435874404) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 1022425977802244128) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 7674701315354766327856) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981044251920580612) (lf 1035914784774340638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3557072917) (lf 918833286070501428) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530437) (lf 1044959922079203408) (lf 119311307530437) (lf 119311307530437)) (lf 7986667575)) (node (node (lf 34636831121431) (lf 95668115193886) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916332548268) (lf 1135019264605634636) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389353549) (lf 1153040261392826382) (lf 8389353549) (lf 8389353549)) (lf 3162383))) (node (node (node (lf 122887) (lf 3211601) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 13690945612) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1022425976594284558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 1153035864151556122) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 954849988058726430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 846767996055027750) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 7674701321951836094524) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517546408279848181766) (lf 98964972961844) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691307031) (lf 102260621656118) (lf 3691307031) (lf 3691307031)) (node (lf 12618104419557713788950) (lf 7231844329804901122060) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304224719037)) (node (node (lf 10805829775) (lf 98967589650476) (lf 10805829775) (lf 10805829775)) (node (lf 34638576148511) (lf 8486466160781729382484) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114456223) (lf 8560027921910960783380) (lf 17114456223) (lf 17114456223)) (lf 3326231))) (node (node (node (lf 598057) (lf 3440987) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 138552290541646) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 7674701306558673305632) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 11678048302) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 8264925065921484406828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 1044959919931719728) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 1153049060707205182) (lf 2023651) (lf 2023651))) (node (node (lf 204821) (lf 112159112331340) (lf 204821) (lf 204821)) (node (lf 34638710399003) (lf 1135024762163740726) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 5682263785514463297550) (lf 1777753) (lf 1777753)) (lf 17249067199)) (node (node (lf 6509830175) (lf 113261375242286) (lf 6509830175) (lf 6509830175)) (node (lf 4228358193) (lf 117654455795798) (lf 4228358193) (lf 4228358193)) (node (lf 17248821409) (lf 7231817313704694988822) (lf 17248821409) (lf 17248821409)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3473723) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 12482723894) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1135033558256975974) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1153024868766679062) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3211625) (lf 1812062219) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 819290) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 846761398985261082) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 8560081975002093977638) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 15435874311) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 954858786567913518) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1022425980218163268) (lf 14430150867) (lf 14430150867)) (lf 16980549845)) (node (node (lf 102815008776339) (lf 126452897726564) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 7896161338824648720460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627905638552) (lf 1153009475066789902) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 117660227125306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1022425976460066828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 7969714100451206758426) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 17046683748) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 140752723378208) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 8560172052492199690288) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283283) (lf 94566926286892) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 8265069185507607035956) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 140753059471464) (lf 119311307415701) (lf 119311307415701)) (lf 139654554501334)) (node (node (lf 34636696870927) (lf 112160789856286) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 8389304397) (lf 7674521155976508391444) (lf 8389304397) (lf 8389304397)) (lf 3326223))) (node (node (node (lf 1171591) (lf 3408215) (lf 1171591) (lf 1171591)) (node (lf 335909) (lf 13691125836) (lf 335909) (lf 335909)) (node (lf 5973286983) (lf 140752723230734) (lf 5973286983) (lf 5973286983)) (node (lf 128108541313192) (lf 1153012774809681952) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113810124955787) (lf 3359103) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 8265105202209998159902) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893198023) (lf 1022425978204897318) (lf 13893198023) (lf 13893198023)) (node (lf 958515) (lf 1153029269363392572) (lf 958515) (lf 958515))) (node (node (lf 118208171532435) (lf 116557158711350) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421737) (lf 954876376337989686) (lf 3691421737) (lf 3691421737)) (node (lf 16577667287) (lf 7674638245168773726220) (lf 16577667287) (lf 16577667287)) (lf 1153060609606975676)) (node (node (lf 105014032031887) (lf 113261241024556) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 116556286345300) (lf 69823216672815) (lf 69823216672815)) (node (lf 139653010800798) (lf 7969840197942238478356) (lf 139653010800798) (lf 139653010800798)) (lf 3277083))) (node (node (node (lf 1384583) (lf 3195229) (lf 1384583) (lf 1384583)) (node (lf 3959775267) (lf 123159530176596) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 7674728328156437577760) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 1105974) (lf 3288604689) (lf 3288604689)) (node (lf 3288719405) (lf 963864884029079596) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461164236816) (lf 140754334122032) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 8560226106682844512324) (lf 2056403) (lf 2056403))) (node (node (lf 729113) (lf 954876379626373198) (lf 729113) (lf 729113)) (node (lf 94905178124557991190806554) (lf 126451891093558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 5903633721598635327502) (lf 66526963769431) (lf 66526963769431)) (lf 9445881521099734106302)) (node (node (lf 1008894837821472912) (lf 11677859886) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228259873) (lf 1035951066443415642) (lf 4228259873) (lf 4228259873)) (node (lf 141302345375905) (lf 1153006177068728342) (lf 141302345375905) (lf 141302345375905)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 14362001462) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 1022395190134030348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 1153025968278323222) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 16912449626) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 1044959918455324698) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 7674701309857208188966) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 983045) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 927840484519755828) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 140752723673156) (lf 14430134419) (lf 14430134419)) (lf 8523817079)) (node (node (lf 102265185853586) (lf 8053882887) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389107765) (lf 954875279242330188) (lf 8389107765) (lf 8389107765)) (node (lf 6107586587) (lf 7010555459613533536270) (lf 6107586587) (lf 6107586587)) (lf 3260681))) (node (node (node (lf 106501) (lf 3342663) (lf 106501) (lf 106501)) (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 1022398488803180558) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 8560081968405024210970) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918813498284261508) (lf 3375481) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 139653412798566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182758551622) (lf 1022420480512458788) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718415) (lf 8560181059691454447664) (lf 17114718415) (lf 17114718415))) (node (node (lf 7822230218758660702340) (lf 95666571755566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 954862083089530932) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 972894631594852500) (lf 7674485122781442850828) (lf 972894631594852500) (lf 972894631594852500)) (lf 1040507)) (node (node (lf 88521357615255) (lf 10603937822) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 1035940071998275660) (lf 8523341883) (lf 8523341883)) (node (lf 17114603735) (lf 7674539170375017906196) (lf 17114603735) (lf 17114603735)) (lf 3277077))) (node (node (node (lf 139271) (lf 3178841) (lf 139271) (lf 139271)) (node (lf 860201) (lf 116562057658446) (lf 860201) (lf 860201)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 7674638256163890004000) (lf 892971) (lf 892971))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 1035914782559731742) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 140752723427366) (lf 16040714383) (lf 16040714383)) (node (lf 811059) (lf 8560262131081817030716) (lf 811059) (lf 811059))) (node (node (lf 963857191877664902) (lf 8926462006) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 991287) (lf 963886874261880886) (lf 991287) (lf 991287)) (node (lf 14430134471) (lf 7969840193544191967244) (lf 14430134471) (lf 14430134471)) (lf 1720444884832141422)) (node (node (lf 10671546511) (lf 123156845821996) (lf 10671546511) (lf 10671546511)) (node (lf 140200551866527) (lf 9298167936022699835476) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510223393) (lf 8560181044298291658772) (lf 6510223393) (lf 6510223393)) (lf 3244321))) (node (node (node (lf 1384581) (lf 3514795) (lf 1384581) (lf 1384581)) (node (lf 11611234443) (lf 14228062292) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 1022413882503069718) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 8560181050895361425440) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 13825064965) (lf 10805715087) (lf 10805715087)) (node (lf 7583703085) (lf 94565517000748) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573265) (lf 891816086956720188) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056518695862450) (lf 8560226107782356140102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 1008922873689800788) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 7600977394952135344186) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 7674521152677973508110) (lf 66526963769417) (lf 66526963769417)) (lf 141304291885280)) (node (node (lf 123156108083344) (lf 102266661453876) (lf 123156108083344) (lf 123156108083344)) (node (lf 401441) (lf 1135033558256894042) (lf 401441) (lf 401441)) (node (lf 843875) (lf 7231844335302459260950) (lf 843875) (lf 843875)) (lf 3522861)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 15435874358) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 1022405085738827788) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 1153030366324899862) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3506539) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 15033303136) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 846764697520144416) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 7674692308155511570480) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 837768498751226002) (lf 7822257255745224917044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973385285) (lf 140752723689542) (lf 5973385285) (lf 5973385285)) (lf 8523800663)) (node (node (lf 18144022454295) (lf 138547391594608) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399665325) (lf 963882478497087564) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510305357) (lf 1153025967741452302) (lf 6510305357) (lf 6510305357)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3440975) (lf 1155205) (lf 1155205)) (node (lf 1035923583082487942) (lf 139650460008506) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 1022407284896333838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 8560145018799807512602) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 16912449656) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448523) (lf 1022435873675477028) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 1153035865627951152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 918833288956182580) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405351) (lf 963869284357554228) (lf 3691405351) (lf 3691405351)) (node (lf 1098997070629994644) (lf 8559964867118130970636) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2089211)) (node (node (lf 88521357582479) (lf 10604118046) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 1008919572940324942) (lf 4228243487) (lf 4228243487)) (node (lf 17114603679) (lf 7674566191972782178324) (lf 17114603679) (lf 17114603679)) (lf 3211543))) (node (node (node (lf 204817) (lf 3293529) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 13825245262) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 846758100450377748) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 7674692299359418548256) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 10604306462) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 1134993975838441502) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 1022424879364341808) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 7969930293024530235454) (lf 2056437) (lf 2056437))) (node (node (lf 2214797335) (lf 102263507779642) (lf 2214797335) (lf 2214797335)) (node (lf 8120606761) (lf 1135023662652096566) (lf 8120606761) (lf 8120606761)) (node (lf 14430036119) (lf 1153030365653811212) (lf 14430036119) (lf 14430036119)) (lf 14093884496544902529086)) (node (node (lf 1318945) (lf 11543707692) (lf 1318945) (lf 1318945)) (node (lf 139650796044446) (lf 1035944470581657684) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248821465) (lf 1153049057888632852) (lf 17248821465) (lf 17248821465)) (lf 3195173))) (node (node (node (lf 1646737) (lf 3457381) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 123159664394326) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1022431474689376278) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 8560262115688654241824) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 14362001413) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 837765192095285294) (lf 97318524526737) (lf 97318524526737)) (node (lf 941365585509941392) (lf 1044938474623098940) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131093) (lf 1153040265822011472) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 117656670634070) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 927843785336537146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297449857048) (lf 7231817309306648477710) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3162371)) (node (node (lf 11476967587) (lf 12080332852) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1035951066443448416) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1153009475603660822) (lf 1859779) (lf 1859779)) (lf 3309873))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 12080578612) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1135033558256894052) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 7010555464011580047382) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3506535) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 138552827412566) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 1022407285701640218) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 1153018272636338212) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 1089636) (lf 1204243) (lf 1204243)) (node (lf 97318457376912) (lf 1135002771930923054) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 1022431477373730878) (lf 5839167571) (lf 5839167571)) (lf 7852564565)) (node (node (lf 10404368998033136959498) (lf 123154362826848) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4094124085) (lf 927853680135880780) (lf 4094124085) (lf 4094124085)) (node (lf 123709622493337) (lf 7231844330904412749838) (lf 123709622493337) (lf 123709622493337)) (lf 3416479))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 112162668904506) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 1022420478901846028) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 7010483408616565243930) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 917604) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 1022431475360464928) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 7969849220534656024624) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 86870345056286) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 8265060178308352278580) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530389) (lf 140752723771472) (lf 119311307530389) (lf 119311307530389)) (lf 17114783975)) (node (node (lf 34636831121423) (lf 98966650126366) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150198964) (lf 1144026463994593356) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510256205) (lf 1153049057485979662) (lf 6510256205) (lf 6510256205)) (lf 3211535))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 335911) (lf 123158993305676) (lf 335911) (lf 335911)) (node (lf 1646665) (lf 1022431474152505358) (lf 1646665) (lf 1646665)) (node (lf 15638249672) (lf 1153049058291286042) (lf 15638249672) (lf 15638249672))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 7600977379558972555294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730831) (lf 1022420480646676518) (lf 16040730831) (lf 16040730831)) (node (lf 13577312604388730732592) (lf 7969849227131725791292) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87421443301523) (lf 98964099989511) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 102262634922038) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 7674566187574735667212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224653501)) (node (node (lf 12819112095) (lf 11543167020) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 963886876543598676) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010866382) (lf 7010555462912068419604) (lf 139653010866382) (lf 139653010866382)) (lf 3162395))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 139651802185806) (lf 3020251171) (lf 3020251171)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 7969849211738563002400) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 12080701492) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 9297942734051098345516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 140749300326448) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 7674737355146901635140) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 112159112429644) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 139646433181750) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 5903624714399380570126) (lf 53332287348821) (lf 53332287348821)) (lf 17114783983)) (node (node (lf 6509830161) (lf 123156980039726) (lf 6509830161) (lf 6509830161)) (node (lf 4228358177) (lf 117655797973078) (lf 4228358177) (lf 4228358177)) (node (lf 141302345441489) (lf 7674539171474529533974) (lf 141302345441489) (lf 141302345441489)) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3506491) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 13690830902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 1135033558257041510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 7674701301061115166742) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 15435874394) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448781) (lf 1022425977399590938) (lf 5436448781) (lf 5436448781)) (node (lf 8389500973) (lf 1153018272770555942) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 963865985285799982) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1022431477776384068) (lf 14295916739) (lf 14295916739)) (lf 16980549813)) (node (node (lf 102815008776331) (lf 8926396516) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860085) (lf 954875277229064268) (lf 68723570860085) (lf 68723570860085)) (node (lf 977398781112287384) (lf 1153011674090078222) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 12482986042) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1022431474018287628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 8560009910810986151962) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835723) (lf 3424627) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 15435956326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 140754333990944) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 1153029268558086192) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 94566926385196) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 8486430114392524308532) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 140754334580840) (lf 134704738771093) (lf 134704738771093)) (lf 8121032793)) (node (node (lf 34636696838159) (lf 113260301500446) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341815) (lf 1035940071327170636) (lf 4228341815) (lf 4228341815)) (node (lf 1567305452923551820) (lf 8559964871516177481748) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3178773))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 13691191372) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 140754333843470) (lf 7047028807) (lf 7047028807)) (node (lf 128108541313192) (lf 6936768493214165762080) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113811198697611) (lf 3383707) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524477583) (lf 9298122870339612098590) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197967) (lf 1022431475763118118) (lf 13893197967) (lf 13893197967)) (node (lf 1007735) (lf 1153030368875036732) (lf 1007735) (lf 1007735))) (node (node (lf 711652314142883974) (lf 8926216246) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8120623157) (lf 963883575726948406) (lf 8120623157) (lf 8120623157)) (node (lf 14564384919) (lf 8560081960708442816524) (lf 14564384919) (lf 14564384919)) (lf 1153060609606910140)) (node (node (lf 10671579279) (lf 116559775957036) (lf 10671579279) (lf 10671579279)) (node (lf 69823216672799) (lf 1135023662652145748) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 1153024868632461332) (lf 1843297) (lf 1843297)) (lf 3490079))) (node (node (node (lf 1646727) (lf 3277149) (lf 1646727) (lf 1646727)) (node (lf 11745468587) (lf 14227898452) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 1022405086409916438) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 8560172043696106668064) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 12483338298) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 963864885774172204) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573325) (lf 855787289937690684) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 1153035866970128452) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 113258624122958) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 1135033558256894006) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287332425) (lf 6493929531958414721038) (lf 53332287332425) (lf 53332287332425)) (lf 141304359002337)) (node (node (lf 123156108132504) (lf 11677925422) (lf 123156108132504) (lf 123156108132504)) (node (lf 499761) (lf 1135030259721961562) (lf 499761) (lf 499761)) (node (lf 1153045214162190496) (lf 6125039690877872898070) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 737334) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289283) (lf 1022398488668962828) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288167) (lf 7305793441184017317910) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403045515) (lf 3359083) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 17046683738) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1022407286104293408) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1153025969352065062) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 1089656) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 954862082686631988) (lf 12148170899) (lf 12148170899)) (node (lf 963886882651390098) (lf 1022431477910601798) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147479)) (node (node (lf 102265185853578) (lf 138547391594596) (lf 102265185853578) (lf 102265185853578)) (node (lf 8389107757) (lf 9298113888429124780108) (lf 8389107757) (lf 8389107757)) (node (lf 6107521051) (lf 7674638246268285353998) (lf 6107521051) (lf 6107521051)) (lf 3293449))) (node (node (node (lf 172037) (lf 3375437) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 12483166266) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393151171) (lf 1022399588314824718) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 1153018271965249562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 983152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551566) (lf 1022421580024102948) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 1153030368069730352) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087049461892) (lf 95666438012974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 954862083760619572) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070630109332) (lf 1152999579327774732) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1007707)) (node (node (lf 88521357615247) (lf 123155906297886) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309039) (lf 1035940072535146572) (lf 4228309039) (lf 4228309039)) (node (lf 15101255839) (lf 1153006176934510612) (lf 15101255839) (lf 15101255839)) (lf 3293461))) (node (node (node (lf 204807) (lf 3211609) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 117661569302606) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 7969786161343779700768) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 86869472477214) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 846773493613166640) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 1153040264479834172) (lf 679987) (lf 679987))) (node (node (lf 963857191810515078) (lf 138547391594550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120623145) (lf 116554944118838) (lf 8120623145) (lf 8120623145)) (node (lf 14430134423) (lf 1153024868095590412) (lf 14430134423) (lf 14430134423)) (lf 14093884496544902529086)) (node (node (lf 12819095703) (lf 11543543852) (lf 12819095703) (lf 12819095703)) (node (lf 140200551768223) (lf 1035944469373681748) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332287299617) (lf 8560226080294565445652) (lf 53332287299617) (lf 53332287299617)) (lf 3277089))) (node (node (node (lf 1646725) (lf 3375461) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 138552693194836) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 846759199962005526) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 7969930276531855818784) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 13825064967) (lf 11879456911) (lf 11879456911)) (node (lf 7583703081) (lf 1035922479812231212) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556881) (lf 936852083230507068) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 1153035867104346182) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 1035944471454072916) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 8265060181606887161914) (lf 103916399583387) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 1153003977508569102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304291885280)) (node (node (lf 1335331) (lf 112162266251316) (lf 1335331) (lf 1335331)) (node (lf 1441185969645944864) (lf 138546787582042) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811075) (lf 7674566193072293806102) (lf 811075) (lf 811075)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 917558) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954873085387358340) (lf 1022407284762116108) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394310) (lf 8560226081394077073430) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 15033368672) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1022420480244023328) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 7969840213335401267248) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 16912449543) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 837768494254080052) (lf 1482805) (lf 1482805)) (node (lf 5973385237) (lf 972891875365814352) (lf 5973385237) (lf 5973385237)) (lf 8523800631)) (node (node (lf 18144022454287) (lf 138547391594616) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 1008918473160212556) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402715) (lf 1153029266276384782) (lf 8389402715) (lf 8389402715)) (lf 3244301))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 113263388508236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1022408384407977998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 1153025968546758682) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 17046683768) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1044959919126413348) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992464) (lf 8560262124484747264048) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84022336846697872777953286) (lf 98964972798004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405335) (lf 98962758123572) (lf 3691405335) (lf 3691405335)) (node (lf 1761367) (lf 1153003977374351372) (lf 1761367) (lf 1761367)) (lf 2056379)) (node (node (lf 105014166282391) (lf 10604183582) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341871) (lf 9371954909019137376334) (lf 8523341871) (lf 8523341871)) (node (lf 17114521807) (lf 8560009907512451268628) (lf 17114521807) (lf 17114521807)) (lf 3227927))) (node (node (node (lf 335889) (lf 3342681) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 126457662455886) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1022420479438716948) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 7969840204539308245024) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 11543814188) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 7527055302971760164908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412361) (lf 1022425978875985968) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 8560226103384309628990) (lf 2007267) (lf 2007267))) (node (node (lf 204823) (lf 102263507845178) (lf 204823) (lf 204823)) (node (lf 991273) (lf 1144030862041055286) (lf 991273) (lf 991273)) (node (lf 16577650839) (lf 1153035863212032012) (lf 16577650839) (lf 16577650839)) (lf 17249067255)) (node (node (lf 2214846489) (lf 138550008840236) (lf 2214846489) (lf 2214846489)) (node (lf 1144019321196232862) (lf 9298194957620464107604) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101272225) (lf 5903651740395191353366) (lf 15101272225) (lf 15101272225)) (lf 3227941))) (node (node (node (lf 1384601) (lf 3359079) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 14362116182) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1022435872735952918) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 1153040262600785952) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 14362001415) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 954858784151748654) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229322190992) (lf 1044959920737026108) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121131061) (lf 1153049061915164752) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029859659795) (lf 8926298202) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150619963546) (lf 954865383637680186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509781) (lf 7674539167076483022862) (lf 123709622509781) (lf 123709622509781)) (lf 3195139)) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1035951067114553440) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 6494001593950499291158) (lf 1859747) (lf 1859747)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 138550545711156) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 138546787516516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7674638250666331865110) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3539303) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 139652339056726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996941) (lf 1022408385213284378) (lf 5167996941) (lf 5167996941)) (node (lf 7584194605) (lf 1153024869706203172) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 819207) (lf 1543675923) (lf 1543675923)) (node (lf 97318323159184) (lf 1144009971319881774) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107603027) (lf 1044959920871243838) (lf 6107603027) (lf 6107603027)) (lf 7852564533)) (node (node (lf 10404369013426501148690) (lf 123154228772960) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124077) (lf 927853681478058060) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905638600) (lf 7674566188674247294990) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3514795))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 113262180548666) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1022421578413490188) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 7231844337501482516506) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 983140) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1022435873407041568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 8560145030894435418160) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981059645284720644) (lf 810742499852582956) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996995749) (lf 918833286741590068) (lf 103915996995749) (lf 103915996995749)) (node (lf 117112149942421) (lf 1044959922616074328) (lf 117112149942421) (lf 117112149942421)) (lf 17114783959)) (node (node (lf 17044242358287) (lf 10603642910) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198956) (lf 1008918473428697164) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389402709) (lf 5682272796012252938260) (lf 8389402709) (lf 8389402709)) (lf 3244303))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 13691027532) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1022435872199081998) (lf 4899528773) (lf 4899528773)) (node (lf 15638249640) (lf 1153011675298037792) (lf 15638249640) (lf 15638249640))) (node (node (lf 81605370723245044522893318) (lf 3473789) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155307) (lf 7822338308443889827870) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448463) (lf 1022421580158320678) (lf 14027448463) (lf 14027448463)) (node (lf 974965) (lf 1153025970828460092) (lf 974965) (lf 974965))) (node (node (lf 118207768879251) (lf 1135006071070359604) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 1135009369000722486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384979) (lf 1153009474932572172) (lf 14564384979) (lf 14564384979)) (lf 1153060609606975724)) (node (node (lf 105014032031895) (lf 102266124582956) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 1008922871206723668) (lf 34638576082975) (lf 34638576082975)) (node (lf 123159665295518) (lf 8560081965106489327636) (lf 123159665295518) (lf 123159665295518)) (lf 3195163))) (node (node (node (lf 1187975) (lf 3490139) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 117661971955796) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 8560145022098342395936) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 1089590) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 8264952087519248678956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 140752723509296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 8560181070686570725444) (lf 2023603) (lf 2023603))) (node (node (lf 270361) (lf 112159112495180) (lf 270361) (lf 270361)) (node (lf 94905178124558541550665754) (lf 126450683117622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 1153002877996924942) (lf 66526426882133) (lf 66526426882133)) (lf 17114783935)) (node (node (lf 10625756950164884619280) (lf 11677761582) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 516145) (lf 1035945568885309526) (lf 516145) (lf 516145)) (node (lf 123709622460577) (lf 7969687076654419230742) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 13825065014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 138546787582064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 7969849206241004863510) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3260777) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307602444) (lf 917594) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167947789) (lf 1022431474957811738) (lf 5167947789) (lf 5167947789)) (node (lf 7315497005) (lf 8560136018197622521894) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 1089648) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 1135002771931398190) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1022435875822960708) (lf 14295916691) (lf 14295916691)) (lf 16443416757)) (node (node (lf 837756402512576650) (lf 7517011975) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860077) (lf 8265096220299510841420) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 7305658328797149446158) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211529))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1153009475872096282) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552868493) (lf 3539315) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 15436021862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1022408385884373028) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7674737344151785357360) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 94566926450732) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 927840487338524724) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134704470204565) (lf 5903597691702104670220) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164312)) (node (node (lf 10551816850933027127318) (lf 116558836432926) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228341807) (lf 112157703045196) (lf 4228341807) (lf 4228341807)) (node (lf 1567320846488993868) (lf 1153003977911222292) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3195157))) (node (node (node (lf 1368199) (lf 3473751) (lf 1368199) (lf 1368199)) (node (lf 401449) (lf 138552156323916) (lf 401449) (lf 401449)) (node (lf 5436416069) (lf 1022399588717477908) (lf 5436416069) (lf 5436416069)) (node (lf 15638003880) (lf 7010555469509138186272) (lf 15638003880) (lf 15638003880))) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 86869472395294) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1022435873809694758) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7969930291925018607676) (lf 974947) (lf 974947))) (node (node (lf 7895918115861830975622) (lf 8926298166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 450601) (lf 113255738097718) (lf 450601) (lf 450601)) (node (lf 135804250415303) (lf 1153018271025725452) (lf 135804250415303) (lf 135804250415303)) (lf 1139548161054703804)) (node (node (lf 12819095707) (lf 117659287601196) (lf 12819095707) (lf 12819095707)) (node (lf 105015911243935) (lf 1144030862041104468) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510288977) (lf 7674701299961603538964) (lf 6510288977) (lf 6510288977)) (lf 3178785))) (node (node (node (lf 1187973) (lf 3318163) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 126458065109076) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1153029267484344352) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 13691297868) (lf 5436219409) (lf 5436219409)) (node (lf 3288719377) (lf 963864886311043116) (lf 3288719377) (lf 3288719377)) (node (lf 114912858316945) (lf 1022421581634715708) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859763) (lf 8560262135479863541828) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 963886877416013908) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 139646433427510) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 7010438366023221690382) (lf 66526963769429) (lf 66526963769429)) (lf 141304291885280)) (node (node (lf 123156108132496) (lf 139649654702126) (lf 123156108132496) (lf 123156108132496)) (node (lf 499745) (lf 126450683117658) (lf 499745) (lf 499745)) (node (lf 1859683) (lf 6493974572352735019030) (lf 1859683) (lf 1859683)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 15033172022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747322053) (lf 1022399588180606988) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 7674728322658879438870) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3391851) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 15033204832) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1022408385615937568) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554371571884) (lf 1153035864956862502) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 12013723795) (lf 983047) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 963869282075590708) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1022435875957178438) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 102264984453258) (lf 126451354222599) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 963882477154910284) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696388194831515674) (lf 1153018271159943182) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326217))) (node (node (node (lf 303109) (lf 3359055) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 12483231802) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022401787338113038) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 1153024869035114522) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 16912449648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920480632667160590) (lf 1022425978070679588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 7969930285327948841008) (lf 16040714415) (lf 16040714415))) (node (node (lf 954862087250813060) (lf 98964972421172) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 954862085102796852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 5903624713299868942348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007675)) (node (node (lf 105014166282395) (lf 10604019742) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228309023) (lf 112158240014412) (lf 4228309023) (lf 4228309023)) (node (lf 17114603727) (lf 6493974571253223391252) (lf 17114603727) (lf 17114603727)) (lf 3326229))) (node (node (node (lf 335879) (lf 3227993) (lf 335879) (lf 335879)) (node (lf 11879653543) (lf 13825163342) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 1022408384810631188) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 8560081971703559094304) (lf 909387) (lf 909387))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 1134993975838277662) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 1022420481317765168) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1153049060572987452) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 139646903238710) (lf 1253401) (lf 1253401)) (node (lf 434217) (lf 1035944469373550646) (lf 434217) (lf 434217)) (node (lf 118211661586583) (lf 1153025967607234572) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884832141374)) (node (node (lf 12819095695) (lf 126455380754476) (lf 12819095695) (lf 12819095695)) (node (lf 105015844126878) (lf 116556286427220) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401054597152) (lf 1153035863748902932) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326241))) (node (node (node (lf 1253521) (lf 3391845) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 139652204838996) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1022421579084578838) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 8560226086891635212320) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 13825531982) (lf 14026940559) (lf 14026940559)) (node (lf 91882494582086001678942224) (lf 1035922480349102124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322191048) (lf 1022431477239513148) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389599349) (lf 1153040265150922822) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 116557159006292) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 918836586081779770) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048106303450790821912) (lf 5903651735997144842254) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17249059040)) (node (node (lf 2617548835) (lf 116560312827956) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 139646433427546) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 7969714098252183502870) (lf 811043) (lf 811043)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 810742502202318980) (lf 983094) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 954875284410613892) (lf 1022408384273760268) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 1153035863883120662) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 138553498501216) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1022421579755667488) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 8560136023695180660784) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 17046741118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074917) (lf 7822338320538517733428) (lf 4094074917) (lf 4094074917)) (node (lf 48933972254741) (lf 1022435876628267088) (lf 48933972254741) (lf 48933972254741)) (lf 7986798679)) (node (node (lf 34636831121435) (lf 139646903238776) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100906021037) (lf 112156897656908) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107603021) (lf 1153030365788028942) (lf 6107603021) (lf 6107603021)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3490127) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 116561923440716) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022413881966198798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 1153030366593335322) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 139654889193596) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 140752723410980) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992432) (lf 1153040263674527792) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 98962757812231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309031) (lf 1008905280094470196) (lf 4228309031) (lf 4228309031)) (node (lf 48934106488855) (lf 7674539165976971395084) (lf 48934106488855) (lf 48934106488855)) (lf 2072701)) (node (node (lf 10805829783) (lf 138549069316126) (lf 10805829783) (lf 10805829783)) (node (lf 8523341855) (lf 1144027563506401358) (lf 8523341855) (lf 8523341855)) (node (lf 14430101663) (lf 1153009475469443092) (lf 14430101663) (lf 14430101663)) (lf 3277079))) (node (node (node (lf 598033) (lf 3359067) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 13825343566) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1022421578950361108) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 8560136014899087638560) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 11543085063) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 7895990184446622285868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 1022431476434206768) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 1153035866567475262) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 1135009369605242938) (lf 5972893719) (lf 5972893719)) (node (lf 11511308763640348606488) (lf 1008923970718318646) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 135804116066455) (lf 1153049057351761932) (lf 135804116066455) (lf 135804116066455)) (lf 141304358953151)) (node (node (lf 53328528793625) (lf 139649520484396) (lf 53328528793625) (lf 53328528793625)) (node (lf 139650795946142) (lf 116556286525524) (lf 139650795946142) (lf 139650795946142)) (node (lf 17248821457) (lf 6493947550754970746902) (lf 17248821457) (lf 17248821457)) (lf 3260709))) (node (node (node (lf 1646745) (lf 3408231) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1044959918186889238) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1153049058693939232) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409704) (lf 963865983540707374) (lf 97318457409704) (lf 97318457409704)) (node (lf 1008921229322158224) (lf 140750105632828) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8389566565)) (node (node (lf 50031738740763) (lf 8926396506) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 102262635184186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441764553) (lf 1153006176531857422) (lf 119311441764553) (lf 119311441764553)) (lf 3260675)) (node (node (lf 11476983971) (lf 12080414772) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9298194964217533874272) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 7305658333195195957270) (lf 57731139018789) (lf 57731139018789)) (lf 3211577))))))
set_option maxRecDepth 524288 in
private def p32922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be417882f315c92be658782eb15f1144e379811f2061144633a827d04f61bcc2888513006140ce7308ed10baa3b52818c6750ce6027c7c7502f9cc20fcc75044b98972100421e502d8132034a815c68b04160a225fcc7350e662fe2814c5fd0cea086c15850279b360af474a502382ee07ca713d023149d37ce0dc85ec9b0b36146f981a71c4d409600f80210321408e53a859f152540864df81e3153d1c8677f88748c1b17cc35287210c19407e134875587921d52306c2270c191d5635487310ea94076477901b8b46240280cc6ff0d121d0639887408fe3229c3f850179d0e0c8c6e650158bba07c2809c2691fa93c361348f0c9ecf0a4c33e47558e823d9c3aa483d914e20f2808c31b0de5403e13383871fa940161759004a01b1fdc4054f219e421b5a805c24119a12f1e5e38064a0130b241688380a00f01945e380aaa00b098c161487b914e21ea3d1c04311761e8c06143dd8e761cf416883dc8f2322c43c88064a00721240f388130fad400643c88b9118934261f48d0885970b2c11b4ff590a61ee645d87b89157230c45586d697db079c7fa87bc97a721543d7c8bd0f5d2f36228857a978f3fc43c74ba9975233aa5c7c59d171d2ea61f98cac973b2f1c2d58b9c971f168c2d08b8e9747041c09f4b9597462e545d4859f17a52e562cc859b17292e8e5f68ba30b4a2f323cdc171029906260c4879a8ffb22e43fe4fff8e0e22b645c88ad0dad215e45888569ffb1f3c7fdc8bb0f453fe60f38ff790ae3fd645887d29fe7210c7f8c8bd0f353fbe0bb80ff01053fb60808082930b1e6c45e87ba9307260c4c280829fd716845454fe98af61e4e032879310b13f9e22a81690baa15ec2758fe590ae22c442247dd80960b9a0cac8b10fb9064e0ca802503253f8e0ae816b0a8514ee1b48fdd0b2d14ce29986df0a753f8620183fb0a613f7e18c83171f313e7e39d86b51f3d3f76407881b10d13f6e39d87250d5a1daa135c26704d608327b5c7391ed53ee607f81f09f0b3ee43b5484d9172213244ac6610d7a3e1444a483f90e620fa7ecc10301053dbe40d880e9107229c44148cb8e6e0f147b7480585d60b123aac8cb100a1b4639987550da20d927ebcf1b117d3f5639b83ad1edd3f4e08185011fa302041834fcf87623c0a7e6c1b903d93df63438f7c906f233441b4f738be63dca7e5c0f501a53f26214860a9f8f1b8418b8531082a00c27e2c6290d7d3f0e23b84a29f83119c04147c591761f127dfc79300c93ef612e864c900721bc4014fbb8a12150a7dcc6e706f13ede34d87529133226433048c18e621c6c3ab47858f0a23027dac4db0d813ece13b867c9f4f3e9c426485f919a217a3acc7330eb13ec603d8faf80fe07aa7d6c6a70eb11d3e39e874e90e31c743ab47878f0e21c27d5c11502a9162e38585348b0f161c03f858a86071434287803085ff0c0c03c82fe845f08bc1734fa98d521ccc38e83cb0ea93e9e45c88d088fb11fc23e80309f4b1ccc38c86a10ea9183e2f9860e9f4717e435784390e5218927d0c4771f053e7e1e8876a9f3b17e42fe82368f171e2c44a866090cf1e1c4334f9b918621827ccc47b08f200c227ec4fd10c13e5e0168190880b0274202811d00613e561cf8693055d3e4e16583049f230bcc35f4f8f8bf617f40184f8d8e361d4a7c5c6910e993e2646088c311413e1e77f889e9f0b233444f4f838d2a3d127c0c69b1eff1ccc3aa4f7d85e61b027bdc0cf04ee0f3c1714f7984ee0b8a3fccf6711951e263c487f8910322e44404f7784d20b0a7bac26305da0b0a44bc8970cc13dce214860e9ee3220c453884e9edf0c3c1b24f6d84d20c3c1b547538e661d4a7b5c70b0e8d3da67278e05033638c27b3c8cd117d1fde45387f69ecb1fdc45388d29ec7036406b802500ee053a7b0c2350d6208e27afc06510021e4e44e87928c270fec21e42cf809e184c1678236867300fc12a81f904350cbe19786e106713d7607f81f29eb7013c12b82cb046902c601d82a101613d663d78189917a1f420c3c1890016061a089c11302221bca7abc31106f13d562a3854b0de53d4e12782531cad3d4630b84611e7d18662fc86190cf93d3e0fc82189e9b013c136826f046d3d2e2fd841a9e8f3d1c736844f1ced3d2665184491949132e265840108753d1e22b84531cd53d1639e82710cf93d0e23b867c9e7309b479c4001801e0004290840c9e7f013c79f4f41821e04ba79fc239005e10fa79ec5590aa61bca79dc45d097e13fa79cc6b105c13cde028846101053cd673f86bb1cf13cce3b18e589e6317e439d87250de53cbe1538f269e5b3c9c0598f2b8d2a0aba794c0f903d13c9e01d80b08fb722f43ed4829809e20a2792c255009e07e411c48298472006c041475b917620a21e6c7330e3a0f343ad4f2388d6020a790c8ad1172202278fc10d02693c7603b85889e37233440244fd8f0a233a27bc4f700f613f278cc311066d1d3e1bd837d0dc219ac3a74f178f7a22c43d34f1591ae0fd440cc78910313c4e0bf836a835f04ec0d74f118e061a341cb87409e130d9c3658f089e1f233c403c8c3100d3c3618683649e171ce43a74f0986d2194c3a04f078f4622ec42048979186225a782c31704713c0e39a817f06d13c0640a8eff919a232a0f7c70b0e9d07b60f6807703dd191e03b807d060d191632280810c8d) (ReplayFast.packedGroup 6 0x348a86fc2d107bd437668b8ccf0c12349a86dc51d02450b1613482c4919b116c46650d990de234286bc1f70419435614e8218a1a73b841f38ebea19b09c48668748a1a305d481d50cf84e20df2866c6e106fd432e18c837ea19303e405c50c782de054a862c0f301ad430e3d787baa183023c0c850bf812a064285ec0f10171360e0d38d82a17709347df50b987a209dc7cf86e7070142de3cf87b2a16b01dc18250b384ee0e02857cfbf215d42c638987568a2b047428a80290321229e1e888a6a15f21642bb47498d260e7c3a44b7b822a053a05fc3bb04c602fa5bbcb7b09b22dda856c1ed032638ba398c3890e6142ae38786f288731abc39484390c3942a6236864ea14f082c3838604a14b0e3444d50a38d521d62850c70d0e91427e13682e2a13b09b433e509b84b60c1284cc3730de5425e0468030a12b05b40a650938c4e187a05fc0bf0d560b12707c19b033e383a848c08100fa16427ddc13b0e463eea25ac475017e1aac25a508f861e0d9a846c17102a5422e23b85c6a11301e403e81ea914f1ad413b88a6a10f01ec0f850858cbe165a841c50b0a69420620a8530a0ff01dc280507d86220cca83dc36f032541e60b7814ca0ef01dc2c85075870e099c1b450738d6e19f2838c27106f141be18886f2a0db025c06c506b84e23d5a834c27b20cf09f4181506581223c9a831c213055d3eb61df8faca0c31a341ca8740a0bf0efc3ab4fa79f4e150a82ec1ed1cd1416e3fc8740a0b31ac430e505787f610ea82ac6ad0e4a117c236861ca0a71ab439286250c3a414612c864ea09f142c298504d8336384a825c41b0a61412612c8234a08f10344098064a08b22e426a5043915e1cbc459c87d1165410613b82e6910b0254068454588ea142443f88851f3620fc4288597096e069c2a2503f85c60b9413a8238a07b09dc1bc5039812a0362804c113025d401e3e3840c9fcf1df43d24fc9812a3f2a7e3c09501a53e1607b80d69eeb1a443a34f6d820207aa7b1c5490b1d3cb634884a89e27362c0d18d749e1b04540a64f0984be193241dc83b174721342a048d781ea035a466c3fb087d230e18c8fc6917b073c0c848bb8066401a29dc7370a7522e60259038916f00ec79647318e623c22458c0ed1fcd22be38f8fc8914f1cec7c248a58e6e3c4a44ec73d2011226e39b8f0c913301145d142cb809e0b2a135c03704d5224e34f8f74911f01347b1422f84ea08ba446c3c11ed921c63998870826f00ec09b43698e6e0da2301c5f10c05048601a81208c1717cc305420f806e083a108c0370421083601b820c881f00e4207440d80721032208c0390821029e01980a6815300cc05440a38066028a052c033014902ae01980aa828301140a0413f808a04fa0a1c045028504f6022813c824b00d409240c180860302062c0430189030e02180c2818f010c063422b808e08aa116c047045908a60238228824f00d409344138072104a091c035024510b6024842c885f0124217442b809210aa218c04908611d5e39987568fdf230c3f74877918621da43ec8cd10f91dfe44e877e9047227441147e9913a1fa23efc89d0fbd1e7e44e879e90e7227444747a9913a1ea2423c89d108d20be44e882e905b22c44464821916220823f3c8b10fcd1ef645887bc8f6322c43d8481b916220b23f9c81b0fe5214643988508f9b21cc3e64891914e226243cc8a7114921be45c88b6904f22e443c48139026209a435c81311252176409885c9093204c4244833902620ca40fc86f11211fee43787fa8fd721bc3f547e190de1f823bec8bd0ef91f8e45e886a8f8f22f440f4797917a1f1a3bdc8bb0ef51e5645d87e28daf22bc36b466191361982032c79700c91e3e3ca80648f1b1e3c03247838f1a019200ac78300291dfe3bf80148f031e0400a477d8efa0052407c80f1036235c7bf4861919e230c43085969f5b1ccc7d643658e6e0d921b5c73706d50d9e39b83668b2f1cd42cb46058be2181225cc051097140b6025902c8f3701343cd4fcb80963f2a167c257059d3d860278f60816303ec05841ef8e7207ba309c0510c253e561388f949ef71adc7bd4fab809a3eaa7c5c7391f153d5e39e8f56899701442654f4f84aa3d3a7a8c2591ea13d0601e8f40846b013c11a4237809e08da11cc04f047108f6027823c887f014421f444380a2110a21ec051087910ee028843a88830144220476b8e761daa11dc04f0475086601f82189e0b013c78243818e7a0e023a5c7390e9502de01d80b6816700ec05942038bfa080a203c5fb080d04d601e8134826300f4098412f807a04ba06ac04b01a9036602580d88c4b17e43124f1f807a3c7a0a7c04d029d0546026815082ab01340aa4153809a054a06bc04b01ad034602580d081a7012c06940b5807602d205cc03b017104ce01e8132829b01340a6503b807a04da311c5f90c4518862fc86208c3f17e430f461d8bf2187210bc03f042d087e01f821e843700fc10d421d807e087220dc041083510660208418883f010420f441d80821072210c04108410de639e837886f71cf41bd437d8e7a0df21bfc73d06fd3c463988f108e9b1ce43a647498e721d223a3c7390e8d2fe63988bf89f3b013c7ce4f4b80823d2a3bdc77b002940e60688097206f026433e503580ca04843d7878e961f36940ce8e4495f33b043968ebe95cb)) (q (ReplayFast.packedGroup 6 0x204c20951db94de18a453651d98bf2280c500862913fd445623180fd093a140279fc3f319c5368e54c86291535367e11c82de9b3b03f427c4d8d992a0c8c6294d6799560fcc6734c4d821e023c7c74c4b8bf201fc03e8648932701e407f80f92051251603c81f2927f040c27f48d98d361c4c7bf4055808a01546ba47938f2615d22abc6630cd60b8a219c82f10b1015602a80471b22312c62680491b3e10cc30d85570232185c6d283391b1a23646d1872d128a476c191812f1acd0806100831a91b3011c6c88c4b189a01246cf84330c36155c08c855e8aaf01246cf80471b2210cc30b8da50c36015449f8c4d18961b8419c8d8d1326368c294852d1b3a23646b34433808e36440248d9f189a312c21982390056080488a85571e7e054288ac0491b3e011c6c88433047200ac2af8da31e4a363402a893f13263694230864a9327264c3968d9d128a14bc8ec455f82e24452219c0471b223c946c680491b3e020403e84331b46154421f802d02a110ce0238d9104b2369403e80550e5a25141918d6700b3043409740558092367c2ad80471b2201246cf8055086605c479f8da30c2e1cb46d24055927e0c7428b800700aa10cc09680591ace21543d78124886710cc49f870f008e36440248d9f189a312c2af4059927e145c02a805902de05c46c58da323ba15ea219c93f0092367c22f808100fe01ec387843293271cb42ff8992a3cb0fec20e493f8092367c2ad893e92f3208c42c493f808e36440248d9f1ea2369449f8da312f201fc22d81511b3a04348f38d6692f324fc6d180491b3e011c6c88f511b4a47940a8816d1ace1cb428e8978a3cb00b408691e51acd479e28f872d12f1479639689790a3e10746ce493f8092367c0b8845f0b19236619185ff127d157e0a8802d0232186c21f4433808e36440248d9f189a312c2198239005608042ab81508867368c0238d910092367c0268c4d1896185c30d8da502321cb40a888d90866020a2abc5570abe1bca8f1c3f31b2d47863e887af02413cfe03f807d1e7d477e086816d02a147760248d9f0b9a17546d0845d2212156c016815100ee3cea8edc16d23b30c8c6b351d783f2085a7bac70b1ee9475607d8f268c47095c12f8622a1db142487651d3862e09ec1bc51d18c4a412430e51cf8d2a0ad28e6c1751e81465637c9194a39703e425451c981e622128e3c0ff204547162848596a3871c747bf51c1873a44a28dfc5f90e5242aa8dec7a90f9546ee1ce90a0a157142c85551b9a0b61d4a457c5f3115d27864f6835313c146de8308f891f2146d672983e71cc5410e34e85f30c5e410a8d9c8c710f21af28d8c6350e5d181618f8604a35f05fc6f5519387723dfa459d1930e5d182e39788b30c1546b617f82f31d4146ae7bf865906c946a643788a2a34f0bcc14451a58e5218727c8c6871f211e2e3c587eca3471a6c1d98f0ea343099c1b2519f877227828cec76d1ed5461e34d87130c6a461c7bf50678de245d4833837ea337234c43d8605040a0cc28ccd18d11a521de43b88a0a32f142c2c751958c6a180a8c9c877116946460bb8f6ca31f0adc159821304e600c28c6c8790d7d462e381838d0e8146267c38752a30f3e1c35e5185834e43f28c1c323041946060a881198232045c379517f811a03c479380b321e203448bec4770d6e450a8bdc8330f5545e613a82330d620b7a8bbd1670f0512b60838124894b12b433484a4a00703b480184e6a2eb0c5c13d837ea2e7111c1fc8123227e10328b8c173026145be3f08824a2db1824115516b81da1f4c42281e709ce066425790f0a2d303940198161024e1ecc3cf8fbf000a02928b3c7b90f2a04f41148199057203428b2c03301d21e0a8b1c49b083545860728033008a041c8afc78d22bb1ebc091515b8cd619ec25451599fe2029c13f821e8f8720cc3e147fb87f2103217bc78f0ff60bda5a4c3bd075e0ed45a45121a2421f628abc40d10261e828a7d14f0c9945560818500a2a703f427f51518102453e03e858ea29b449c28050b580fa42d2008c13d002208a28a5c6d90dca14d28a4c177227a451e03d81f2a28b198c33784a8a2871a5484e51418b9a07ca89fc8130f6d44f60bb858ea27711b43265139810201e427f47a381161e8a89bc1150f3544d607c9022a26711343c85131820613fc897c081060944b6341870307261d02895c69322531c347855127892e127c33e5125849600dc022815d1f7d14a629185290de5448e08d808f06e6065a890c7950455447e08d86f2a23b041c091511b83fa086a2a7c54f0b19446612a8234a22f14ac09851158aa20542889c0790c9544460878130a21f185c326510da16e048a885c1090245442625f855b0875441e04780b2a20b026c0c851038f2a1f62880c7e10f6943fe1a181f7045943f604380c3014a43ee7f887a4a1f3021c06250f789fe43d603b858ea1e7042c0c2813f0f7a1f22878c08d01e2034a368ceff1e361b42787c7370d9e224440588d30da11b3e36786d31efe3c3c1b250ef84b6086a7e0c5a314892fae0d0815b21ca042c3d387bd027d2f460208fc097932fac5e8859d17912fae2d385a117d52cde38287070df22cda876c7150ad61502875cf21113540068008602a1d3042c09e50e781c2037c72950e58116030a871c0ed01c636026e0c035007200dc6e050e188aa) (ReplayFast.packedGroup 6 0xe3651889ff071a2aa2938c3f90c1210b20e5c1cb110949be15182fea22f043c88b526d8e161d2a935c0f11e4d49a601d80f9010512f625e84c90cf944ae23485e50a01389e22383f9085610345cec7c71055226e1c283af11352e5637b87408da30ecc13386d0971f0e848954b8d971e2e545ce85a70b522e325c7cb8f17290b5671382d524d216ac521526994d20b562d085a3147d0b2616482d50cf9499e08492658a4245ca931c1c916f5498629f813ea21f04241918120851f01f403f910e850f0a1c329828ea4bf119c327525d8ba214747fbc1e71fee15d2106c1f70fd61f8410682eb045142ee01b815f008a116485d525b82b6042c0cd8bed0279496608481650a3a495e0918bd30ae94956266902ca4a7134421d4f1d80f63c72843c177210e44f2928c24103ee0842927c4d11f8d49368618122a49701dc03d858ca493025c16480d4a48f079c7ac8122a48b116c26890569e47040c7915243859a08dc01380d4a48300e42288fbea47f022c0604d5187de0fa46a84cef87de0fa4677523d8a7e31fa91dc0e5015548e604a8f8e9b47368c54b4beb81be2faa91bc04b00ce0b9c182523581be3112919c6bb19492f563178bd4965b1824596521b8642058c0904bd982b22f5e083813c976f17e45ec8bd708162edc5dac62917692f6631a862b1766102c5ec4d0d9a1a34442278d22a017486c8058cbca4630c9486b522f8f66048a916c0f1011a0342915c03f00760ad267ec3ef19f948a607280890145335e1f783f319ad43be2fe90eea28f01fc8a3522781de0384622522582da0434098522383860b9a910c3431629487e90f8c5d063e315290fc321064632ca90ec07d042a40ea17bc69305ee1b74785521b849a091c6574d0d88ae114c686521981ca03b46164bfd97fa2a72909ca490c56291a5e0cbc1178948461688304803f007c03380b2a3ff109c64951fb808630f28f5c08d01a933066608ce304863342660c251048e33028f3c45f23f5461e630853f189d45a62138d2a9feb0af46244a018d02461a213c5f914010bde36e86930e8e109c2f182f697bf29cc1ac89f697b705cc81d4bd78bf22f7c5eb862917b53e9609f8ff50ae92ab60878134940347ac9078aac884f0e842138a0099433d040348c4c884f109c8f54a01963a34ac58e8ca902ce0bdc2e683a10d261db45008ca11f4a0a8479f4fa580b231fc33a827f05623e94618405982da01627d2c0e5007a3d2c6498f41021e01a485a8f8f0572021404a80a318921e640d08ffb01813d2e07280890336028c0c4c18903cd32862fe8ca0940332a42fe8a0123de328610d825b1e7d28062fc8a03140227fc50483f307d21a647d2868123312ff62fc8bfc85ef0bdc8f383a106b227f25feca970c5618d45fe4b3589462cc601280b293f332141918c5085ef17e43228b3123ce0e8417b84271951264e2ff8ca0884f0d648ec42f79326145c17b8b3508d2479c1d085f90bfa17ec90c8f4b0a56120c24e91ff0b1e10fc4fc807d043648446338cbd23de30c468c824b22d2109c50051ff87422cd417b84690dba1a4c3a391ff242527e61ac89f8a4331b74349874713260bdc59a8469074247fc376853902ea484c2c7521582b604fa909c4ff1a1f16f43bb4993874217f417b8b3508d2479c2c8807d043643442fd841d16621a4c4c98c671a2247bc8f649938bf610743398d0f09560a844c9921506b2484a90bc049008a31e290ac3f319b5484e8f6920d87e631628f6c52113ed264e6508c53192a36342ff89929a1f47fc2804b359662479c58e8b3523ce2c749088d2698cb00940974bc38a42319259ac72d16692f062fc8bc30c562f0259ac5d119512cc634983a105ee47fc8f386ed0bf217f42fd86dd204607cc03f807d02de05cc10d864b0a6a10745c88b350ad615bc5e18b31178218ac8f74b35966a349a5c8c6e30dda17e42fd8561097e10f259ac6ed0dba14d46878cbb18ca17fc19189938a422cd217bd1e7074217e42fe869305ee47b44c9902303e601fc03e81730436192c33986ed0bf61b7429a841d094648343968d0f1976347c63284890bfe14845c8520d9a46173c69351f19a561cb469442f7a3ce0bdc2fc8645242234aa17bd1f123ce0e7c1d0869305ee2c749069211a4222ab62fc8aa5955a18ac55252118bf2483e3178635154548362e98d22a413078c4dd4b298bf217f411c4b1d8bf2191217bc5f90c8a48248fd8ca300923d2465286730bf609fc6548b2904a610747a5852b0952314c15382a1006a058c6c68c990eee1aec07782f70ec62c741d78c9e9653329433984a3194212241ac8b28a4171d8c3bb4b298bf22ca43158b26a413329433985fd010211b4232821b1952128c6508c950bfe12241ac8b26a3e3481c8f88ca6a40f174c2e88d1ea40b17f4901c25d0435344e689851f1a51480626390f0a3ff01bc03c80fd020640a28fec81f0f1d47ee2fc85fb0a9210fa8fcc80706c9238e47088e3010547de231841aa3eb073c0c951f3868631b28f8c5cf1949313601e8c4ca3cf1b743498747153a0e842fe91e723da264c0f9807d02e6086c50285f90c8a47ac8f7ccbd0646319a8f6c06f00e207ca8f3c77723ce47ae2fc91e9954e2ad43148aaea3cf17e43228ca903c617442e989bd1a4e348c87bc5c30b8211a487b51db8bf2476c53851dd80ca))) (q (q (ReplayFast.packedGroup 6 0x46629c0c10d029d4bae34f92eaa6ff00fc01e832ea6fb084c101537b8d0218d443d8879232a122435e537987da46628bad37322e9466634d868111b218d48cc502b87220bac131902aa6ef0e444e64fd7871209a480c8fd71fa94dd6230843a9f8b0bc47e25373804e00ac0c84f158d520bc478a87588f170bb4131878b0519462e86c88d88fe740ac3f988c8a0b7416c7bf50a5a3163f5c852460d8c5218321c5c30d071646825eac63517a9453607e914c91871bc446153698d064da29a3c5d91ec54b2622892c8841b092c106525d82d24972952c15b25492f4e0b28bd2a517111c945524d82ba493291bc06b246d491e0b09246a0871c7c82145118e7a1442407c71d101d25e62258978a63f11649a3531d8d064c7a975c68326393c5e0d38f168da30e1c36852af82164aba973c0e325cd46e638991b8a5d3042c975529d81c64ba293cc0e5253946160459278a2c303748c2514f82b6458284ac10d21291b3e236914e8cab195436750298cca40a29b5c6ad26d5470e34d91c2a6b3057c9ac534388b24d0a99fc163267d3fb60268feca21f058c88752ed81c64bb293dc0e324f549c62299270a50f116c943526182be4982918c24124613d2e0ad8f4aa48703d4921537182c2048a87ec0dd21f945b6123916ca307092c8c1454f88da153a7e0c59d1f814d5e2639356a2c711ac8b144c188c2130298ac39d26294a7e0bb929ea60f11ec98352818bb24a0288bc175222d497e12e925ea6df119c20d52c784b24b1a86bc24121ad46563409194a49f073492748af8d4622ba866c39f219943e606e90f8a1ab096c86a50e781c6439a871c0ef21c522660ac88988597095c165488d8e6e223209bc173026d49ae046926aa6db05cc888524981ea492202ac04300a9479622d91e4a3d703c48f550578d2207ba7a7c45b20ad12e622e84b88c27116c30948cb807e3d3a407c3c5101e232a9b5c72523a14cb618a932ca6d3416c8e1525782ca495a850c3a121414d9e23685908c431ac43105365883600a405a497982be0fe429f841112f215da994c5cf26514d8e07e80b8a2df114c2ff80b31e4e120c13f841322de4d3a9b0c4690b194d7e3488f0aa6bb117425f8440a6b7149c29786f2a6b314fc0858140886710cc2ba535783a63e129aac02b02a14d4e022815f0f214d46040807b060d4d3e12385ff03ee083a9a6c0f501aa492481b42db84f20b6c81b534b81ee131c7e3c1cd1f8d4d2635b84d4a1b704240b290daa68f094c9a2c16b0f214d0e0b5872d0af5002601c88210f220024206534181f64c22783cf0709cd4cfe1918126a67b04040f9533b9fe24be299cd0530c894cde0ce923e8047008c20d5303a6062a2453485a715254cd60809022a66705d42c84f2384be3c8a998c09d013619f2997c1010a01184604e848089831844260843ca5bb03f496e532d862600c2995c25f0c9d44660fc91189fdb05bc7f65329889e146c24492c9a5921032837c73d20dd4c9e35a83d50ed54c96189831508f94c8e164932181ea22e298fc2f320c23e24360531d85e21afa98dc45d08794c660b981e8a1eb14cc298870f1e813c5e93b810b1e2d0b9603d90f485bb0b9433882dca62f1d2c3868a04a62b3d5c38693138cd63c2a740ce8109454c462fd841ca61f03cc7e3530d8a7e3b32985c0f92613023c7935303a60616642ce8a748acf1c7c2b39042a3731bdc8dc5307815a09cc04f4e818d2a3c9c252420b84163a02982c1850f8a1eb25ebc10717ad4c0e54f85a114d544760ac911ca603156c0a752ff90b215e297ec72d06462cea926c35f249a04f28fed1fd0c85447e21d9285087d047608e911ea5f7123497cc08725f1251603e8944a5f3037405252f780fa01e40f452f583ee08a2979c039089e3efa978c021003205d4234808283130394044818901494bbe22f8082a5db022c93d52eb811200cc076815b033601143c18fbf0f1a1f143ea8ff1030a079c2cd80a4a5d312348c252e7835649ea884c45d22114b960e99200a5c71174261843aa5c313440e190f097a7048c5e98576a5bf20cc03252dd893a02ca96dcfbf0faa079a96cc5d303cd4b5e28b8590a5ab117c0bb85490bba163a20cd15f0f3a145c052848308314b4e235864e856f05dc2c842ad855a19ac15b52d18a7a163278bcf1702794b3e0bb9268a59b181c11c52cb836a45fa964c9790ae94b1e30b8238a3c347840f352c588da1632961c0f901654b0629e81bf02a54afe07c8f26a57b0fec22d8418a577127427c52b988ca162295bc0e90916029295ac48d01494ace04480a4a563112421552af82b6066c5f6813ea55b05dc07981f0a49b200c3e04bd782b249345eb52ab810e037406152a988be10ea953c1cd22fd4a960839246a547023407880b2a543097479b529d9fe21f1c94e529f88d2179c2c7529d891e103400780a4a2670124899529b8032008404141fd83fa0c6a94cc11302614a5e0e49136a52b123c052529382321e6a948c3fd08354a3e23484bf0a9210ea946c00b01494a2e02483f9208d4a26323826d21694a1e1fd88cd08764a16357861ea50705848854093823a065a048c091012619f2940c46902e215342c4527f88ce107293ec2c10181475e12a91d6a4f712c40615279834e0af40605277834e43928afc03522bd49d601a816508aa457a939c1bb22fd) (ReplayFast.packedGroup 6 0x1f9c008548d810e0302a45c2a12681522675f8dc90a3e3ab2a43c39f28d552160b98f40a9071ecc092548181f60c1aa3fc77f0f96060a839c27720e5000e7d280030f255026083915e8ca7194c3a05121848244829e6c45328114e5e13d9396a7070e249e652e7877a4e0a8c2c08b25cd1c6607091848c1f1c64307509d8e724272853c68b214d51f62f491c6a2ef011c8bb519b8df2466aa3dc16122bd0ff604c83fca8371c94a0d547988ca1632a3bc4d7095151d62d28a40a0ef01ec83b51a98c6a46c48d4869d09be1af2a39c6351555519e0459466a8e304640a64781903e1e02a37c26906c93ed63428fb4a7b71a7426f93daa8db1c2ca1f546b8d2607baa34c3fb0835488e0e29222a8cf069c879546589be1b027d2c15f1f490d1e0238045068d516638785310a6a105ca2c54638a6a14e42c1841aa8c307e4901545f8e6e1aa41348890a8bb46548d884090ac614c28d8c6f923612e1626f84e317094ac639c92b0a8b7119429c5459825a020a850c4090a71417634990a0a043408482e545784fe0e9aa2ac59b13a122be31788aea24307dc8908210a8a715bca1553a786c20e8a9b4c6a71efd0a7e39486b10c3d0a46148829f0cf94ac635b909c8517098c176828aa34b1ac48d24117822e055243bc63510ed46ee34d9368a17f4e9c3124f21839a42fa459c04d00960762452d2df2561146628c88d8901f099c407468f8232055227cc46b09f1196e31a88b32329141e1ce8f570cd646ea1e1c73704ce11c4347436b87860c3c39b850702fe0dac2cb865f0cb63c84452436b87860c3c0bf836aa8a31c4c7db44fd89fa3e32a27c69b1f194b0e9988196915b17e43228d2a8df7023c96145198c6a17c438987330df6234c468887b10de1464456544d81760b9aa25c76b0d66171a5d1cba311a11a8633882b28c1f1a843074755871e099c346875497f718d45fd524384ae490a595c0f301a52c965958b24a89328bc1c48a9e967f3b543968ed696572cfc26d8b2aa88f1c9c37947ed8da21fb2193c3270de5511634f93baa70305b49c054438772285aa20c3bd2355364e7278e050342364a05fc2eb017d50fe3bb874aa86f1c343a546558e661952369c737100e1b4a8d5c6a91efd3f7612a82368daf1a6c341905a8cbb1a44a1b46558caa1b5c4568f6f11a246aa32ac65d0ca92d067ee859695e31a6c8dc4ae795ce2d041c88af095cf0e4c1ca8ae6a87b3b54765851f1b99029e04380dd014d50ee28b9302a87311942c84fb38e761ad47d9512f80f644baa1bc70d0e8d50d639f9302a81f503c1c046d38da622aaa19c47502fe0ec429d442188c61082a18c5d31d6d2b8e17982f115c550be3b181d8a82f0e74a0b542da77e50aa9f0d33127c150ae1a98a16a84b4efca1294298b3216945215427a04605dc03d8590a84b29142cf8a88a84716944e45421a2b60b8aa0fc17703e14f769b3846d27b950761e8903ca8371ab430e509d8d260bdc84e53af85e24ebaa0cc4650841505e1e89384a82b0ba415954138f622112a08c091016d503e13883a88da719743698364a81b05fc54a540b87020df418883a8a81317fc207540788ae4b6aa02c277079e0df2a01c311271950062d08a949ebf4fc455a472f9ebe0d7a28cc72f0a3246529ffc5a114294ff602780510c494fee33d82b08fd308a41b4c7e90f7d0b16178869f06d20b140ce83f4a7831a649e053f186a628729dfd3bf27e24fe2449c22711253fce7f984e6a7f3168454853f1a7e24fde1a98a14a7eb030c9f9cffd03cd4fc62d093bea7df042409051e1821205848f04f599eb2079a9eac69d0d7d4efe9df93d515794fb63f58780a02300b40179010a7d71cdc187900f0e463c821b4c3af04d20da2301c68b10f61fc4301828d0812028425246038d16180a9f4c09909014f9e0128130a7cb0fb41f98e5ea7c703b495753e1823a065a9efc07f27bb01f432753db8d0218d435e53d989b61af29ebc69d0c6a1a0420584db10ef465443b86bca7ab4efc9bec3531445424e3fb887905861afc110909290d30c4c9be48638d5a1c9430f436b8e6e218c43488ad1ede19741b553d38f2245aa2a2c4290a8a22ba9bec26f26f94f4617983f4a79f00fc01d82ac890b121436053cd870e27729e5c4ed08ee12a29e4c40b27754f1e03e807705f94f1607d80b48d1f1a3c44843fd87fa12029e1c27106220e6c1bf506b873641aa7dac69d1f694f0631786bea77f1db4607cabb06a62882605ca0706b22aea603cc0f180e18ac60544a18c6a303224cc499094219f2859c3d121654ef685a939ca7771a0431a919510ee1afa9dcc2f113c14ede07d80b8a76b198c33784a2a767119420e53b186222c62989d31306fd4ebe34f86be9f2f00a47cb53ad879e4e129d5c0651092139a9d4c07b00fe07a28fec45723f904ce0ba8132a74f014421b803084170e4410553a581fa4c229d1c8cb05be0b9c12d938ea743135c252487d90fa227a822c6710cea19ec822539f8c8e4e7607f81e8a7370f9c1f48e5496332c6455e409d813a023c2544b1986b20d4c58c539982060c1a9cbc31726e60e029cac68705194e4e016841ca7231cd428388aaa71f03d418345678df6159a460c3bf1181470e1dc91c2a71b09dc1e78380a7170efc3ac5389811e02da9c3c09d0321418e1379062a70b09dc7ab538385e2)) (q (ReplayFast.packedGroup 6 0x215c3d886730cda02ec26b84d502fa19cc33285ad095228f22d6c1990b5a03e4abe81e88b5b066405d9529194e436c629810d270205b4098853d0a2e05ac2ba417d833219cc33285fb29fe1194a79841b0a2e12a42d6817d2b06314c0b18122ab0703e4ac0c17703d11e8e07180bb0bf2184c46684af09ce156c42095290f4553c669594f11a4955f602086ed0bf601fc03e806900ee05dc988957d083555fe2f0933caafb516437686dd082e14d40b9929b025d55ee2f18d24aaf31bb436e8534aa0b17ec2319504a66b179c99a5577809a0454a5b55758bb206e48c854eb8dda1b742f185dd0a6a4c4403694eb296e0454640557383721bb42fd86dd2ae6106c29a86730cca17740bb84a901f207aaab9c6ed0dba55c62328534aadf1914919556d8dda17ec36e853524fd55ae84a8560aad305cc0dc8f6caacf06cc0f550fba1f6028a5ffc53f255d2fce37186ed17bb0134028856097932f245ff8bf317b924ce1a28932a12f012c84b556582ea11a42c74d118bf219146885563821a3e3a909c5f9242555862e98a44a7cf4f9c7934fc1953a167455d4a4f9f822a7c2cd8a4eaabf128c95184d4aabb0d8c1a28a0a99b7043466d555b804a45c2aacca930b52290aaabc1732679549e0259526a9a717e42fd94d2aaab15d4a298578a96f17f42fd803b296d554e12b82cd1f3955462a6858e9a23109c688554f810e028aaa6c2d10395552e2348590aa830424aa05549864a0482aa3c047048e1e32199c6ef0dba53bc19990eea06b041c81a554585420bfaaa1c08d016155060b08120845309141a1822895f70ee457d553f81be03ac61f553d8c5618a455a553b834230daa94d5292a73066c0ce8c34aa6f19b433a85f91e4a43bc16f4f898d7e3e24a6655358692288aa99c33f19a154c61d68a22aa5f0f9c671552d8bf217f4a89c25704711f76a89804f0cda19d41e787dd2a271bbca89552b81e64c62a94cc6d034e30e2a93c03d0bfa17ec04a810f00615036a0689c0aa4b17e42fe82590471548e6388c7f0c1231e28f9d1f3192d54862da9094aa37546c68a5519aa32328aa8fc4af0c254386870845908ae347a870d0e11a4d5476226844b1a4d546e69186091999546664b86091951545e29a93109a17342c2ff8cb6997732ec28f8c54985330a4617851f1829544ea89938caa2b17fc65d4993932632a2a89c18b031a3e3a62ccc5919c154460e7837eaa1f11b4a76c25f299d344e2fe94ec98d3344c634550d983632641408c94846f096411b4c89990a32241408c18863f325418f8c9caa1711b4a67550984ae3e7217ec07300de0bf2a83c2b1074d541624e841aaa07174c68a55018bf217ec2a8843e999332bc2ff8cc8a9ff14aca79499393263252a7ec4d10c25336e0e9879a98b3316428f8cdaa9f706f40f84cbf997e0c8c63454f984b23e72a7bc5f9222701ec88954f58dfe1a648db54f388ca4c42a78c6bb19cd53be2fe829b29db096c10c5233995248cc64c54eb8ce61bb433285fb0dba118c23284a90a6a107aa74c00b26e148e608a92389feb3fd466854e7a0ee539623484fea81f50ac54e49038d1a2e521bdd40f06f52406481891b0b3a240277dc5d30ba23beaa71c2eb05e624d2a70c50b0b15524e7ba85908d4f1a9ca4954df80d201b42c754dd8d5a1c949fe54ad961e39fa8c6d4ad07c252b4341869b11b2234c1f6918ca95b1a0ca568b94a54300fc950455f88be157c2a8802d087520161318804a9b73f9c06153f5859222e2977c08727e9404e1a1822c910f014497747898d560eb41138aad10fe221c403878920260fb47bb54d99eea415c385875d2131535e3498f0aa89b1ddc3a34221844251321c5c3b30715532642b857a8d4b1a94a6454d5873a4e12363c6c71efd534e22e843ea9a31c6c7bf4aad8e3e2ab232ac5050e361952a67c5f90c9553363418740a997189430f840126e953261e09013044e403416154c78e1a446419854c584ba0862a61c31704f60e02a60c091016152fe8ea8d56a97b1c3419954bb8ec6432e70581a11b313dce3bb8f74955b1a8c7b94135826a2ab486554b98eee1d32a5bc08f006152d6386803f007a0cd2a52c70d066152864658625294a187a386c70d29412fce2cc8bf29e5709c41cd8f2a8c171c5421486a30c154f6634e93d896cb0d4c5b254b38cf6128a9e4cead0bfe3a12987c1b5261d21d620587130d3646549e488751dfe0f9c7bf518b8e26462c8d854b18b4229e2305c62b0c1552be2dc8a62a7771a24389869b0c6a52b480c93bb07c64de2a56c69b118e22fc43c8eff0d7e0f9c46c53d98c6a4f629ffd0510c491c3e07780e905191c3638693ff06a61c3a386c70f06a61c329fcd37914e14366389945121b246c2386c70d1441428e1dc88708ff30ef485147598ff21d62584cb03078a2c22387d4ad0e1e4fe4539436b8e460daa56cc62915b152b6a56870d17e952b63878a730e1a52ae2d08abaa9531a6c3ac45458e3e1512a53d3bf0ef15296230825d0c9d183e02480470c1d528e2a685868ea71a9c3a953bb8d0218d435f93bb1146146c43791b0a5d7231c43c92eaa9431c3ca4fca73293b0d4c5084c098c5e18a4604549b88be10faa4cc0ff060d525e85b911ca92b0bcc7da4f15877a3c52a49c7130ea5524617882632729464e38e9192a91f0efc51d40118f7a) (ReplayFast.packedGroup 6 0x4794a808534850732a402580410ce619942fc85fd0bf60a0c652845704a649a462983331082058c64c9233095203bc0468031020a472c65394f30a2e457c4cb953d131d472e654872d239549a66548283194a19cc33285fd29fe329c39691cb21aa306c254848d1499472e9198ab4850717e44918ca3089a541460d803308c64c4428b85fd239609fc689821d1196326418e8c9701ce0a0c64e832d18a6058c09387af2a8d472e12985f91246328c22680490bf6118c20d84832a0a306c8b494ff18a60ccc0b18c992307039c45d51698bf6118c20d84832622145ca828c1b0dda17e436e8ca70a6a11640b5872d2a4e320c04480a90f3a215c9a185770b9a14f446684c71946171c29f81d318d92b26a7f8c530bf6106c24193110a2e306c56487b30f3e1f7c054800d23052b2699f8c5294ff541423194ed14ba306c64c80e70bf6106c24193110a2e53fc629816301561e743d88127063a48146c64a5d8bfa09fca62950c93c7106c33986650202472a491c4c30c25031e58e9168818b34442fc85fb018a12bc30980c712464c4493f846313c521de34088769247344449185f9095e184c32289e3884e348c2588d1891d724641a988ea924723cc37686dd0a6a04042f386ed0dba408c29a48f382e655fa345c5e12ad1031e2fc84af0c26010437186ed0bf6328c2588ca508c65414988841b1836145c241803301ba4be43ce87b110ae031ca7f8ca708961a2c63685610a7e4d4c0af8a7f047e15dc31994cf19511a2e05d804d021a40c40e49094818f145c37686dd18a614d488e85d918da05c4aa840c59a2203140638ca30d1617ec22d841b0906479402886ed0dba32948f38ca708aa1cd429a8c4d0b9e1e8c64147358ce61994254468b994613a62fc817d897e184a063cd110cca17e42fd80c708c60404a82841b090613a461590fd03321a2c9e58b1d02f913a62fd8463083617e430984ed09065414080868b033243f432281e9884e30c2063cd11018e19cc33680bb09aa34440f484670bf2192c05d866d0cea097c12c8cdd19960b8415e89e283d302ec33686730bf2031c26a817d83d23462063c6730bf2184c46685bf0bf6116c20d85b10cca472c34540c58176344433686730bf2108c0be80c5163a031c26a8d2303d3297439a8a5a818f1bb42fd86dd08c60404988841b0906031c87e819903d213a429a41e982e6031c2fd84630836120c87e8199020207a2063d5050202010c618844d018e3084070825111e6248c0b785e12acd248e23193110a2e541460b8923182a29560ac94089247541460b85fb08c6106ca7f8c2f172214fc52a84ed2ad123ce07084632622145ca8280411832248c60b81a724ee1e9c3d887bd11e5248e12880e1089a010c05d804d206204140868c1511ef058c8af40c7aa0a30c423193110a2e02ec02088f71832022c8a080c700b6030c3d387b10f7a23cc60b804d206204340b18c14818f541460c914108c617ec20d8101008219942fc80c70572542460f86090582309c491816f037a07c49e58ac8924730648a080bb0dc61bb437786e90bf21b742f081c512463ee40b9851291ef06e447b40c788c64c4428b95050176010460c91410116031c3d387b10f7a23cc60b804d2062041408681231829450608081ab034e309c60b85e102de53ea47bc5e108c64c4408086ed0dba07c498c81770a6923ce88e810b182a4984a7f8c2e8d1755f40f544e98bce507a062c5f90bf6329423195050836306c2418033010e0374052879d0f323fec06282b909d253e464b82bd1e123262274c043195211342748ca729fe314c0b182530f2113a6021931e82fb108c2248d1102fa1a2c27448418dda17ec36e841f0f1755c420d468b8ce6108c33680bb09ae135468886650bf217ec52d8a5d0d1612a420d8a3d08ce123439a8c308d173444abe8673084619b405d84d709aa1124071804301f21a2c52b930b11e621043c548f381f24502420d57d11ee105c934823f090623cc27388450f2221040b18c50908353fc4208c90a61728f405c85a305ee298a420c483082e139c9348845047e4d123c5c5f914ba296c2fd927f19261cd63158a608d1719cc211866d0176135447b8d110dc61bb436e930b2aee313417b8a630d1614d4ab6856114a629542d38a5929d614fc2138d268d173444ab994f289d319cc33680bb09ae135407180430bf2320c274957718da296c52e88f7189a52dc629810502b21a2c23294f30a2e457c11f862d0c9232a2345cc530dda1b7429a8ca70a3a294a274c0e309ae19cc33285fb0952306c20d8087091a029423287a1194e21242e784e682fb19cc211866d0176135c26a817d09d2167452b44e98ce6108c33680bb09ae135452b817d0b9e173439a85950b32166c27445ef8ec6172a274c673084619b405d84d709aa199451e8a530952105c52f8a5b14c60bdc4e5868b0142199436e8f0b070617e452e866d0cea17bc31486990f16278c27486491e12096417044e99a4e44d4654417d8ce6022c211866d0176135c26a844901c617e42fd817d0906123420d807b08ce210493d87ab109213a452b85a314b62974531862905ee02e46184841890621040cc85fb083601fc03d8a6305ee02e40f48c1a9083168c52b417d8846112407184e710823fec0be92ec8b5b03e498c417d81c6139c42187e3108a)))) (q (q (q (ReplayFast.packedGroup 6 0x554c6488ce10112094405291cb0f3a016427494588fc7039401985f90bfa4be43ce823909d308fc0b39132883f13a46884129803e344433986650bf612a420d84670252107c6938ca1185d107e06281291a2217ec332801f0ce612a420d845b08ce1114040841f0a2e210490381691fd615d442a88591fe21f8c4238f9d108e03b4524848d0bfa30ac0248ab124d129262fc8a49148e18a42754f9d818a03b468885fb0cca19cc254841b08ce111420f85170bf230c47ce8a49148e02ac2d794f509d53fae0628169025234442fd8665003e19cc254841b08b6119c2228841240e17e429e84271a32265c7ce9381149206642149002994312345ffd21314992ac610d832d07de3092094cd110bf6199400f86730952106c22d8467088a01fc036841f0a2e210406292070082347c6168d231a2a05a401980e5009204a412987930a7a14fc5588c7b24c640c2558c53d0a7e31ec0e993808253043c0868bff191d007e0628d110082541400f80db01da03ac5b48cdf009602347c781292a0a29be2138d22825317ec93f956d04be04a45e8401f818a3444a8292070dda17e436e8b1d21c2007c420853509064c448f2806d084e349c6918d1918ce14745378ab1132e10a4abb84e7192621143d892829563147492b9259020a52dc6494a8d95622a345374af395e629b2546c5a115192bce7f58aa894bb074c0a948b1833a2bca00fcca1163a3444a8280c514ba4444abb8c4d0a2e007c2418bf300a2013c2fc890d121223fc86e951b132e18ac31488b09fbb17e46488c8518d600dc12680450f2614f429f88cd19193636026956294bb3444a828b1d21c2031490380410bf217f42fd816714ba109c026810d192600c40468c491896363415c90d519c63f747fa4a5da3fe109c0628d110bf231fc52e92af0a7a2332650cd112a0a2c7487080c5240e010437685fd0bf61b7403f807d00d201dc0ab93110836516429a81291942086c018808d084e324c6c68c489fcb11542738fe50ae94d160ce92eca61701aca674bff97fe31ea934cf49186230bc60e81690ba209343c9523d83360832902c0eb01ca30828e5d20523961e347f880a50ba230ba91ad51d1a2e116468c520582d2056c63e51cb9f7e1e343ea8ff103ce029460b819b1831460e7a492171892311c61d8c13186a310c22c81690ba2093407291778a7e1e4a8b4c049008e332a7cecd23091a30c27a4c037006630726c6c043018a34442fc819d1896079c15c87cf0faa3fec87284af0c26335c7df803719724bb465b4cd7847e3e748054c4b833a4fcc99b4b6981da48d257ac5f90bfa1e348058cef0596335a579c4b120052b2601a803718a929fe0eb80d094bb324c6918c7f132e4f8a4f1cb6b0c522da24cbcd27247a34623dac5eb0ef10a0e63f844d18f1031e1a98a12818b3444063828301891cd61a08bd685071cd43da82830dda1b7403f81772a2d1cd63da8734931f52c454247b58bf601ec4f1473582e60a0e2f181f2841b042c7d241cb989607ca062c0c51a221bb42fd86dd1872072c233927f050653b41068a7f0a69083668880c518720a0c0e58467299e32641278ca501de314c0b180350bf649fc28b84670836012c02086730cca17f412c825d192e32546c680470e6a329c254808d0062041409287b30f6a3efc1068f490686540463647358ac655b2141c5fb0396119c20d927f0096010433986650bfa53fc6538283194a12a422a80f1011a00c4082810d025204ac6368bd1240a057c11f825904be325464b8c99006e0d0c0fb80ef22ed0a0e2fd81cb29fe329c233841b090617e4a82892329da306c3248ca31932297411f8049089605ac8c141cb83960a0ca7f8ca70bf2248c39a95532a3232a43968aae85070a0c65486ef0dba363419a91d88e6b118c98895050506325437686dd2a1a1cd456485348e6b5414141950d195253fc8b441cb839653fc65391cb039653fc6538ca51952012c02085f90bfa17ecaa98c970e6a03a460d808d00620434636872d06862daca7e95188e6b0a0c64a9553192e07dc07a81cb29fe329c6548ca508ae093401b804b008217f42fd8735183602340188105021a31b40af834322ed1cd664b804729fe329c6548ca508ae325412680370bf6263c7df88590e6a107c28b85cf26851cd60508734931f53fc0b58ca6839732a4652845718a6072c60d80e9132e058c1418c952aa6325c0fb80471952093401b80410bf61e347f887af15e6320c959898f22152bceaa98c9701ea012c2fe85fb012a48e40188c6d020a45dc1a2954d193d265e0e58ca9050619d433285f9246654341588af32a7a2bd24c7c5170906107a0e5cc5302c6012c2fd85fd00820234018810518a632946548283192a093437686dd132e03bc64c9553192e07dc0e582b905a22f546c681210f5a1e548b6898f19452f5664f8c952aa6325c0fb8105011a03c462986ed0dde31b408f83452916459c64e87ad2a91072eaa98c97009617ec2fe8041011a00c40788c53192a1bb437786dd01a2074c636811f2916072c64e8337193e0c941a289f0932f4a8c6548283192a093401b8ca508ae265c7df88590f22211402585fb0bfa01040468031020a314c2418bd529e6145c8af4bd598a6115c37685f90dba329c29a85cf0a3a13ac5ea857a932f1bb436e8049008a328c636898f88b6) (ReplayFast.packedGroup 6 0x4be44fcc01f1a2217e44fc8923269632324fcd1e7188527a6688801f08ca1994a7f88410ce6018425494ed090653cc28b80c518621f8c97c890b99264d2c62447a3809203140b080351a22007ca7f884100c2120ca798517089a094c3c6915f0f5e002c09380a5063a43bc99f8c1c83cb344400f84650cca53fc420867300c212a40f285cd020613a626384fe83cb03140f280611a22007ca7f8841090653cc28b91e70f4613a46098c370fc7039494187aba16e4aca274cd110cca007ca7f88410ce60184254846529da03143f181e502c2040c24194f30a2e010406f84e9009a05c48188083020a08fc091915f0f661e7c97c8c31089a30aa3d1c1e51a22007c232806129da53cc28b80c523ce4a5c2748c131892310c61a844d04a6453a274c1e50b9a344400f84650cca53fc420867300c212a4a768103090653cc28b80c501be13a43d190fd095e13fa3d1d217186230ac60b844d14aa091c27ad52d183d13a606280df02c200d4688801f08ca53fc420806129da120c2fc85fd0342069460b828318fe31dc97c82cb1fe2551c63841e58b9a1994688801f29fe210433980610952040c2418465018a305427f84af098e30cc87e81a1033a313c94b8c5080c3344400f94ff018a541403081e50ba6318a0f2c061018a174c0628d112a0a07945b4816100c213a4a4585fd21aa007ca79851708ca32e46228c8f0086479ca7695031a460934226805883cb03140b0806109d2522c07d8d112a0a007ca79851708ca53fc02086ed0dde012c04695531f1e041408f81712a02020c8b49503047e097c0f2915f0892113469141e583ca0186274948b1a22541400f94ff018a010437686ef00c22da4025808d1f1e047c0b8854d14b90186274948b1a22541400f94ff1082120c06281db09ea318c628890b186606744f487ab1ff621243e781e700c2139c3d184b118c127a6062819d1a22007ca7f85f9268a4394a8f8c60921717f486a8d11003e53fc27a8c552a0a318c274948b159221042418465018a010437686ef00960234aa98f8f18ae047c023824102ce5404630844927a513d6274948b1a22007ca79851729fe031402086ed0dde13d4025808d1f1e041408f9247116305c40cc854d02a513d6274948b0bfa43546889505003e53cc28b80c509ea22c4485891118d617f486a8d11003e53fc07d804108ca13a4a4589f92a0a323c37786dd066a19b433985f902e2540404184d504be095c6438c8d192612c4596491182120674923490b818a0584688801f29e6145c2328c37188a30ec61a824b2a02310c024844900b122c6688801f29e6145c0628139121513d606281611a22007ca798517009a014427a88b11217041c92395392a7522c6688801f29fe210424180c518f230d46358449116113d60628b691a22007ca798517188a31ec0d092a489d3031427a85d309d122ee2248fbe89d3031427481610bfa4354688801f29fe487ca798517024e13d40f287b3159254142328cb90496479ca76952d22d23454691844d1f7d07960f280c489eb3444062950509ea03b445d44f59a22007ca79851709d203140b085fd21aa53fc90f81270f5e1ec4a8284650bf233bc16588bb1e1213d245dc3ef19ed13d60628cfd1a22007ca7f8ac91082120c22b954715ea45ac8fd44e9818a344400f94ff07de317220fc5fd1982435480541e981ea55320bec78d1fe24aca094c0f51f8d0166084915e803f2c7402c85fb1a2204a4231841b003e03142fc85fd02fa01e408180f709ea08e445d841e82fb031402c81690bf6344409484630836120c37686dd262214d400f85f90bfa24449028a49047208fc0f489e902fa2e444669235242e242ca9384e882fb031400f81290bf63444231841b00b21b7452481e90bf23c947a485fd047208fc03e823d122248140b484830dda4c4429a8041021a36340a68085019202943f1817c9493244400f81e911773304062801f240a01640b485fb1a2204a4231841b09061bb436e93110a6a145c02085f90bfa00cc5248b91119a48d48b4878d11763fc413f80a525f202140448ab11f1e04ac087821d19112ac62fe806b009608648c1491180b2007c2fc952d122201340288bf3121a242447f9523132e14fc3168ab118552446a968d110252118c98885fb0836007c020891103d22ac6a9680c500b205a42fd8d110252118c20d84830dda1b7498885350a2e007c2fc803301ca29245c888cd246a45a43c688bb1fe209fc05292f91a2602248c19527192617447ee4a49818a03940b48d11008204340b68d8d029a02140cc80a51fe21f444f5c5d103cd27a62138ce289eb17e408184f519c617446d1417d82fa2f1a488c6ed0bfa08fc80594590435242e01988bb0f2209fc140879d11964acc64249078cca17e49e58da28fc717e4021890712163124314891089d300cc3c888bb0f3a09fc14092f9119630ea0becd110bf205f491a441f8cea19b417482e10bf230c46098c1f057a279c4f4862913d501660948d1108c60164a768ce107e6031202cc6ed0dba34440948463262214d42fd841b0906007c61780c501ca13a47f8841f0066349c02c9235199e059caa344e9814a4be40448c472a4e324202cc129003e30bc20f92351a4e345c02480c501ca00cc2fd8d1108c6106c24186ed0dba4c4429a8041009e1f8c62380f72a4e)) (q (ReplayFast.packedGroup 6 0x17c06d801f01ca037c06280612432304c14195531862307c0c08c2b07f218240658c1726963064085819b07ca10bc3e1921487cb0604615853f185e131c2ec94e48197039403080c524320a0c61880df1826554c60f8181185618241f2804b2472032a1f2c01f0bf200fc4c485ff1839032e07280611832031406f8c132432036c06594ef00c2039406280df1826554c60f8c1d003e48641418c310bfe060461586090bf2241c613819f03a62b4a065cc192aa6307c1418c310cea1bbc612837f07ca032c613890785a24d5a065c5f906c6067c51989a90c12032c4858c2a87cb554c60f82831862012c2fc87e9184e0d8c0cf88ed146626a47c786090296534c6154061818a03b406d806116d2550c025808d2aa633dc666890713f227a43f483e51a0927e62fe90d519723134631923104fe4d024f4c0ed00c231ec0628b692aa63334aa18cf701b619d43778c8f06fe0cdcaae8d04866f023419b490781da01842fe80c521aa32e45b49553199a07dc025803b011a3e3c082954300b6017406d87d90fbe1ecc4838c7b0686459a483ccf700763634aa48c62866f0b4453f4061818a54b406f8061066e0c94621801f018a0a0c62485fd21aa30ec2ff8c3d0c12311c62485f910831cb4601433781be01841928c43003e03141418c490bfa435461d85ff0bf20cdc61a952d187a18241a18b66866f11a419b801f01be01841928c4307f203141418c490bfa435461d85ff0076036c02681710106095c61e8609069a20949e6848309f50d360fb805f00ba1fac3f0881f045a49441a68642866f007c06f8061064a310c1fc80c5050631242fe90d5187617fc01d805f01b612bc19b804d108211a494081710a2e020c2088257103a30f43ad92709083037c0308c47003e03141418c490bfa435461d85ff0e5a2a9a19bc4af01be310c06f80c50506312406f8c35003e031402e952d187a49c430488310fd643fa192c4bf1215018603081818986242a030c0c500c20a0c3768665018a522c36e8f0b003e10240258c4d0a721bbc2fe90d5066e0234aa980db03020c944838c67108247b2483c01f0c12318465b852122dd0c9600f84090dba1bb429c86ef066e315c6578cc5064a47b244ec01f0812342c3048cc8830317e45464061809600ec0468f8f018a554c14185fd21aa014c06d86ef00c2131c06a82b9113a241c48592e5020a007c2fc8c6b18de31c463c952303ee0fe48b68a3303021f92485c5f90bf64c6a483c0c5011a036c26380d505a20ae4030804b00763e3c0829553050617f486a805b00ba31fc6688cbd1a0e3634633884102421eb43ca953325e921062fe90d523dd1fa60e882d101a1060600f80390bf207dc2ff877d03022fba141c46b29d90186030808d01b60a0c26380d48f470fe42154283818a0234025803b1f1e0b441418105018a554c02d813d06860d046634283818a0b4415c808d0162554c2fe90d500ba1f041418343198e0f9466242838fd60a0c1f28cb525ea331a141ccc525ea32ca0f2c7e902790316075953f01da337c26380eb240a54fc87881d707d23362030c1992401007e68880c500c2007c90295050f45007e0628d11003e53fc48381e502c253cc28b85fd10820a0c11f825312161e743d88127063a086c58e91ee9083241c0f28d11003e53fc420848329e6145c06289e90fc6479c61549e9818a344400f94ff120e27a43dd8665108219cc25481e5090653cc28b85f913f22974083911d03421ecc90a879f0a7a4be44668c2a94bb007c8f38c79252e3232141c0c51a22007ca7f890713d221040f28161006a120ca7985170092108c3c6844d14ba1f8c485879d0f62447458e8c93252e0a0a485c0c51a22007ca79851729fe210424181e50cca19cc2548a5d0fc64be458e890a94bb17e43228c30920f3444a82890694930fcc66f49e99a22007ca79851703ca03143d79283149253fc420848313d2447452e950514de55dc2e98c7a94df292406285d3191d297600f8c19252e305a524c907003e03140ed80611ace17945fe85f90c8a03140308f3e93d33fc43d794e90149241e3328b1d0f46344400f94ff108219cc254890714ba109c4f480490892292252ec0610bf217f411f82391981292606281e502c2344400f94f30a2e016452a8c932aee31fa4f4c01f1247479c68c4907963a29ba3d1c061018a03b40758cde83cb344400f94ff018a4834030cd11003e53fc23294ed03ca319c0308c6104a61e8a030c0611a22007ca7f81e5182a199442086730952120c06285f90c26248c4f484af1866068487e47a3818a0794688801f29fe059c0308c1501ca00cc2328665108219cc25494ed18ce040c24191330f3a0fa497c92b318be30ccaa68c5083cb344400f846529fe0184a7680c50dde1b740f280e518620ccc19a8c1d064647620f2c0c502c2344400f846529fe53b4a7985170f461e743d88127063a43bc8f78d11003e53cc28b87a30f3a1ec40628161024e079418e90ef0cca344400f94ff108219cc03084a90206119427f85e5197d0796688801f03ca53fc4208061120d27a60f28d11003e119433294ff108219cc03084a929da17e4309950109da2ff463f47a383ca344400f94ff108201842fc89e90f46292461589070c2529264f487a3018a344400f866529fe210433980610952120ca7985170fc6) (ReplayFast.packedGroup 6 0x7c20486730dde19942fe86dd019604bc05e90d506620a8425193b6817b489c61f80e319bd00560628061003e10243398665002a32940718c3900a7128c951401580c20ccc641810b063e1cfc06286ed0dde005408f805319320bbc03080c5063e0ccc641810b002a1bb4377811f01b60094793873f00a632640708c390506325405e9525192e07dc00f818119460fe413f80b30906016c02f805d23e608a48b387eb0fb220743e090d7081a4d6418e851721a2329a05ec061003e10244c980bc85071cfc65584c70bbe43c48f5930303ae04aca9b40bd8e7e007c20486ed0dba2bcc54585310b3a176454b4053804a007c20486750dde17f486a82830162264c64e837f15e604ac1c6401580c2320c06285fd019630e4070808b193243541418c952a5a0c9400f806119460fe4654805300ba00e464b951903ee00543be88330fca49c405e822a86670314030801f081217e42fe8333194a0cdca5b80cb009e014461c80e11932435414189932a32262a19bc0610666329406285fd021e0d8c61c80e11932435419b4363803e01840628333194a043c6298521020a036c883848300b606048b98ca2866f007c629852108121b7437685390506264c5364333818a018402d805d01b617f407180ef18723264065952721aa55345ea431f818a036c18f930905ee018400f84090dda1b74199810f18a614e42908a74866701842fc94b7019601b40278051133230e4a8c80e129da326218fc0c500c2016c02e80db003e10242fe8c8302160cdc18f80cb187254a40708c9921aa0a0c64a899306660bdc17f83070572095c64b91f3027a0da497a433385060c94199431f866e018406280db003e102437686ef004a047c79382f7063e0d8c5548b1d13250d8e030802501b63c9c17b801f243a4bc4653851b14e90c7e37680c5066e0094377811f00c2036c79382f71906007c20486dd0a2e14c409592f115520c7c19c91f314410c7e06d80c50166120c793810b00c2016c02f805d003e102464a831f054232640708c390302328c1fc840d103a264c12c91f3192e07dc8b3431f81b6018433a88b7050632a418f91d8866f018464180c501b619d43778ca501c603bc61c8c992aa649acaa18c9705ee32741bf8337193e0d141b18b468667320ca9485f90bfa2b5c60281d905965462065c03b0bfa17ec84b40c58196039c27a890b14de27a4a6980c519ba31cc0738ce10a7e037461f80611932036c199817307c90cce073801f08121bb436e853718b2299a062ca6f0506242c4f494d309ea032c06e806101b617e4a9688410f6a031463e8c7f2a460cca062d52d050627a4a6980c52aae22723dac5f9194e32a4a8c83338e5a2daa062cd1305ee0ccca96828313d2534c2fc87b523e22dac5b090dd0a7e03146214841aa5a0a0c4f494d323e6210468982f70f6a32041a18cd2908317e44fc8c7d18fe548c4c4884093f327e400f84090686332c6688cc90a7e1cb45f449e98dc61bb44f4856093f30d0c667489d8dda007c20486dd0a6e17e444e8cbb14fe43744fc8d26913b1bbc36e83350bf22d545ab8b15113a47ba53fc01f0a3e514c8c38b6094df242c27a80cb01ce0374074806101b6007c20486ed0dde1b746528c7b188a337c68f9553199a0d0c1f281730a6e318c19983350a3e32e41918b149217032c074890b1a4a03a40308ca501ce51f466f49f98bfe2d9a485c0db09ea408c4854989803e10242ff8cc9068631ba485c46909ea032c06e806101b613a461c44f5819613d42ec80e900c232942f48d2489eb032c07480610dc61bb427a85610b62242cabd8ca489eb032c03084f5131229bc53f89f90bc231b253fc5e1194d29be00f840914bb19cc33284aa93f3173407380dd00c2016c02f801f0bf2178461c8c9919460a0caa983f90a7e54642178b9917ce1d6c20588530ae9262627a80cb01d2007c20486730cca129c63d8d151a3e14fc68f801f08121bb436e8531091e146c5c544f58196037407485f90bf6534c22184d11889032e60b80cb185626240308c1b01b6007c20486730dda199436e91e70bc230bc2558531185a122428d80e31826070c9278ac709ea30624c4c0cb1856018460d898923ce070c60980e3185a534c4f4c45d172107ae0b981ea9313032c61585f90bf627a4a698989088527a60658c2b23ce018460d85f90bf63ec421e8b911313134461680e3182513d606d81a9034e309c609818109a230b406b80ef05a23082065c0cb003e0fe460b80611836016c20484f51826070c4c48c2d01de3084aa98c1f13f227a42e685dd185230bc244853f259127e660a8c17003e102437686ef0dba05dc1998c290a6e307419a8323244127a60308c1b01b607aa4c4c061183613d46098907838617840f644f58196305c0308c1b01b6038c0708c2d1842178427a81f3050630c460a86ef0dba01fc0bb8b9106660cd461792fd183913d60718c2d01c230840308c1b0bc214fc8e38c2e8197305c0308c1b019614f429f8c2f0bba13d460980e32aca30b227ac061183605cc06d83e5838607c2065c01f07f2032c61680e31826018460d817300b6036c00f81c32652405461740cb80c2306c00f83f9182e016c02f80cb18260384610828318621a2c60c810b228204fc3df882f085e182427a40cb80c2306c06d80c582e6070c2f081ea80c3))) (q (q (ReplayFast.packedGroup 6 0xec02084ab090e23ba00cc01912350df600b806f00e60e8418293ce807b005c038806f00e601d44714019802e2384473837d05e200641be86830d3600ec0208fa911a621e49d086c0803300642d588ee803323e43aa837d0e7e1d44038806f00e601d400c84830a021dbc32789570b5200f454e40198eaa00641be87c112ce1bd4386893b017a258a01ec6351305006603780750eaa010401d84a509fe12bc01e85330ac6145c39f875100e201cc3b7858f0c9e14f400c8ef11e76389c77c40198eaa0df4038806f00e601d400c893721b2260a3aac03d007601042998925007a0104299856320360df44b390d912c50df61be87b50eaa25944a0892d0d2a263434488750fe61c4c55a4875802e24d41e589508fe71c0c00b89350d52429482d895b070609c491547b58eaa005c037807312ca24b4182803f131a1bfc45b8017126a00ec1568f2b0706407c4ad4755802e1ed449a898d0dfe1d544aa895a8f6b005c49a894104c60e4c78882eb0fe62632307c60f0c85181634d86be8a331a6c7c8437d8b4625fa136c04514a9005e48a889d002e146448a826d0dee418445f8eff0d36470c368894912aa1ed2136c519122a005c1be826d0c0a4eec4954605925a09b6136889d122909b613680170a32245437b8713007600fc34d86830c0a0ac491582e90706533482d88c710f21afc31a83b9129d18161be80170a32245434a93bb06fa14642d589628a33245449888750a3224a41ac8017007600fc49e8927127609b434a82b10c0a2504174890b127124a6498851926fe0e8449449318a3221d400b803b007e26744b4893104da473c34a82b113360ba44a58947073626544af890b8766466228cc519133a09fc4a683591216251a4a6c519129a25544a3494d8a32252e1ac899c8a33241448a851926fe1ed228cc5190f6a0e744a6451984fe25641a993a71296005ca5a835306120ecc28c895090eb241448a837d002e0d4c43a895086fb25641be496b927a18d44a04959807a01042998563122a241444e90d9002d255e01d80411abe3bc42458efc92ab0c44a5a492986a624a249bc0190b3a25fc31a897c8033006454e899d0b3a2602492c5d909491f06038803d008201d4492401980e200f401d804100ea1c2c7ba85330a72129428585e50b1d005e00c80170f81249629991970a71006e00d84aa924317c47ff490b874e4dfa480c50b0a7122de3448683131921063da89430692254a3dac35306b224da00ec6f10a71005e01e80410a66210435a80710076005c00e8075116e14e437885470b1e16dc2ed85d9094a52d424087b524da42741d148b7807a01042998071007601d438588b70b1e176425287b4916f16cc480484180e200f402080750a6621047cf85db0b1e142c29c870b0ef1210601e804106d71b64372853883e338946c18df0803711dc27f40198f82006c0f88019002e065a0f8c01b00e2007403a884106d625dc4ac88b70b2225cc0f889210b820f544b78fdb0b8615ac4ba843f121625aa0f8c8b712e601c4037819912e205fc0f881e31c5d22de4a58071003216cc2dd815112de248409d91af12e10dae45b895512ba254c54e85b30b7625ec492899113021c141b5495586a6239a485c4291ded22de48588b6929b0d4c4a4490b86a616644a648b78b322602420c01b06fa21044ae8953277e261c45b89870d6a1de448585bd12f5242e4c887050be214142d293eb12ce24bc23b909c916f25b4038806f00ea17342c884ff156a137c1d68763007a010476c8edb0a3e373a420c841113b0d4c4a8484186fa50b403980750c9e0df403880750b9a16442b7803d00821f6431a8dd90a423bba414c35312a91f661a9894e86fb252c1a98976803723e43e083d104ee006c39f837d0fb21cfca53437da94e42e200dc7c10d6a0f4413b806f0076005c00e804100ea006c1be838121721bbca53876d0e8a20a47d982e3099a13fc2528480905301bc039839f060d006e13b87c107a21f643ae891b003618161cf86048fb31ad4038806f00e601d47ed88290fb20b9a00dc6b500de006c0398075060e193c17182df249e187411c47d980323c823e0c99f06a6255a3dad01d123518161368693245514de97c84b11fe50e3607b838c89eb116ca3443e583160c649c64097812e19f21c6c45d098613ea1b4d101221d0d8e0d5923e866f01e403e8c651e4d0cce7b0909f04690c7e07192f285df43443869298850701f404093930261072e39c873d07490606292852d0de503165148599145902f631a869b0d121c4c7db88d3237221ec302405b8e1a27cc1ac8a3680a70d4c505401580a602f4030801518da036c0e54053802a031400f84090ce6199402980bd00c2005463680db2046005463f80bd00c231b4062805b01b6007c20486ed0dba31f44f485310a36534c9818c7905ee4d8c984848318d62f04aab9267230d02f6030801518da178400a80c5003e1024339866500a731ec07180531869005600a80bd0bc2005406d9023018a02f40c080db1e4e009400a801f08121bb42fe86dd0a6227a48b894d303e601fc03e82191652533c4fc889c8303005406d9023003e102436e86ed0a620bdc98140bd802a031405e818084530de40c94181803e102433986ed0cca1b74251853921920bdc16a40bd802a031406d801f081219cc3328b3502e6) (ReplayFast.packedGroup 6 0x19cc33684d4978f12c48c2917b0859026e04a809b05c52f0624e92dd005247da5dbc0fd08c64aea5ccc1691fed2e4620e841b0a2e120c3f144fb820611ac27d4b81859a4d32167c1f9059e013c23388cb052225ac948458982ee16221e5c3cb139d2d1e35b8b4696cf009c5b34b79941a29441e28a2496ef39ac2478d4496eb19943a34b739c0e386470b8dab01d60124223805896d701fc09789f296d303d40414b67804a0c6a5aac04f04b2020a5a3c0cf207d13ce27984f10105297e27184d914bd2d1654d8a4509b6296259ac23905cd2cb603d808106012ca617e8b7717010bf617e8b7509be2dca584ce351c861aec7224af9819e155a57ac02d005e0c6a579c08100fa162256bc70d06220e749894ac986260862563c1ed1c492ac606c80d7004e01e411a4a8d8de614c4204801e94ff1db47ba44858d36099c17983b3070e1b443f68f0f113e1212537c07f20fd295670f848b1a7927e612e833492430c3449049f3a8b614d24f5c1d52129275ea5283130469270e01980e71f7d267e07492b2933b4dec46941e5a56e122c8ab40118216069c0c2400d848600443d380c1001600340f2499b82ea14ac95c49998a9a26560df9380932303749f9894c90e315242e246d591aa21c48588a1e86cf1b541b347ed84ce1a6c17987ed27291a7e13483890d3e0bc434190931016231ca3786cb2999185630a8f2485171a1c145498d806600dc17982869317118c27d43cd82763e9c1e6428b806600dc145483b857e253a3eec23b047a0204017843c8e3f1c7c21486a308ea142441d84b2802f005c3ee4887802e221a4c4c01728b1261e00b90be9307005c7f64981802e4c924bfc017265925f600b8f2292f7005c8c74977802e41a24bac01720cd144600b851092e7005c8144513802e144a4b8c0172061101600b840492df005c7f7496d802e3f7a461c017118511f600b847c92d7005c7cc4303802e0c0a4b4c0171f1d259e00b8f368063005c0184083802e020a4b2c73d0325258e0af91768a8b278417589c88797272c4eb89d10a8a26820c7c2b304e609c40c743c996120f2c1e48b448e0f1bb4850801e8dd71ceca2346df85ca44aa185c5f10e0e0c2c455468f8dda1b9437586df0d1d1d663ac94cc92bf005c2348fd892bb3c4c0d681a51bf5256e0ae813c92b3057c29f84b11fc9255e3a894249177012445d42ef82ea0bba4aac48d2ac11be634093d88c171be430549418cf2250249ec6811279254e39e9072863f010c18f466f8cde532a2a2c6a30a8900260ac800892a3042490d489d81ee22723d1c4470f450cc61888330813f11fc04f4903872a240a3f4c0f50fd1253e06f9336929b0374a46494b8e1a41f24a4c70d20dd251e0da91c8878f1c3490142c5878e0b124a1c70d233522f699888bc928319ac822493d8d323f1232dc6f90cb524ee34391a6927311ac9a3493780724a2a49ac04f246d0ab65db801e8243005c236825f1fdd00260838120800b122c004879d014a001400782ac92630a749a048bb81da22ea497c3e91cc11c86a288721232924b6331866909a924ae290810702b245ca154c297055224a626984cd0cf9249e1d383a906e60cd63868334923f1534846491b9ff2555248ac16913d5243e25584a908c6241607b84fe830305d40c082ee82fb00cc0be48f9833604fa477c0df122123b606f8c4a91cf2aec471ca4d0b462a42417c393072a270a215c7a9105e030c007842a91c30fe4223841091bb00cc074878e916f113c01c80ed02ce1e32452c03301ba1e0a44ec4c301a521d61ac8126908314ac0ba943890531344878480fa6c602cc15280908ae301242b8856511491fce39e8311237d1f6621490ec8f83033c35b83cf20811ed623491548edf03949594755889e115c77346a5806a00cc69b456f8d021c542b591a8894f1c542b591b085db143c0c842898d0e098c176828887cf00a4016819686631c341cd8330860b0fcc1f38e68819b057c09f409f84f2033404f42fd89c6136c5bc42ad8072122c2279046850b198c33882b4803316dc21d4017802e0064470420b8b761de200cc019041623b200cc01910820e241d78285296a0c24a378f6f119240643ec4285932200647eb8952841725544204019803220a44ce4075a5d644b2039c6630ed501c633d84a680df06940d68dee807f0d6455a403b8b6e1de200cc019002e01bc01d803f00e64dfc18282ad00e224bc1ac892680e300649bf803f002e01bc039830529c601c44c8820b128501c600c807300ea193c00b806f060a4dfca71807106b225aa038c03b007e3a0c6a682851d3d006600c807100ea210438683a10f821644352807300ea193c00b82fd122a238448288dd121e23e431a82eb0ade3af2352d42b130d121e1d7902715f10df63a386930745089e13486a48083089c5564019920a005c038806f00e601d44718915002e01bc039830500320bc44874019803201cc03a864f121e18d4760401980321db448f403d870e203a00cc90f007a00649738904803300f400c8fa912a5006600c8991002e01bc0398305007a00fc46987f1008225747ca892f2056250c1ce937e80832ad401e82f10032264400b806f00e60c1401f80410d02234c43c93af2792233c40387f10be209a444d945f12860df49bf892f07061d14243828c8a671c3478c448788de)) (q (ReplayFast.packedGroup 6 0xb947e8858e803711a400d4993932654344ea4ae19cce1aec7314add9ea632747298cdd1a812b665718ae105e20bcc2cd8adc8c7b362431e8df895ab323c6e34ad395b22b543178ad29807117c7b147559c3a068c76e463d835a399a31bc4490ea918c631b863d0c62300a6f8c6dd0e0d375675c8ef31baa390473b80eb049e01240b180589bcf379c70683431d25379e1a0833f1c01311e91685c323d507c662381f095b318d456c401d8dc200726e7cdcf17ae38326f1c66b296525a608f89689bbb17ec8084b2d965a4f1c2c74dd99d563acc6e392671c652b061798ac09b7737bc35d8df89b6701e43274da79b4e32726bdcd7b0342378a6d8c6bb27c9369e7a38f531b62369a592ce5307da396a562cac5164a0d6454e4d9581da079c3e987d50f2222ec3aa4d77808a3652667c0eb199d311635a903e83e307c46228d77035a3772272c0ef09c932766d98dba95a332746674acb953a2b2c38a8a9d0cb62b426b1cc851ac537161f48dc4990b31c47388df51b76321473b4c718d7631c264ec0ef1939326612f8c989ba300e43c8879d091e4a5400790469b8737446e14c7198e211247394cdd89ae03a466e4dd38bfa1bca6e8c339189d370e12582531d05352e07684571a9609b43d792831bbd36ce6db86bb1b7936c626b8c710d7633726d6c3ef07e63a6a6d5d3e507de3a7a200c401087517fe00f848f006e17fc22991dc9b4f3d1c1368df49b2b01240238dfe9b1b03b496c4d83809e095c0414d7989ae3d1c22b8449250e39ca6b7cd971c6a069c7044d6ba4c638d26b4ce591b2e06847044d2f9cb2066c704495d92ba366c73481a11c25001624592b7000a1e7431c88210825328e6978ca29acb379c0d18e389ac736dc7248e57048e3372272c4e501da2fec72b4ccd999a2fee5fd8a9c83cb113c0f24d61889e10426acc15d000935366ae954f1b4132f66c58d47010e32f25b4c04b16d1352e01a845704da551c6fe4d31809e020a697cd2f033a066c6b04d2f9b52069c6b24d178996506a623cc45188e06940d18d6898c3042c63040238a7227cc01180829a2b0d0c1af4d139a263bf42268ef49a27115c2248ef89a23365c87e8d4e9a17096c1974d058806506a67eccfd01ca03b46a54cfd9a8203a47294cc5998a360406e8d4099ef33dc6828cfc958b138c26f8ac49a0b03a40718d2e99fb351406e8d8699ef039407680df1a6533be1f48ea299c338bc6c581a71bf5337e6f58e1f1aea4d1470d46c588d239646e48d971a9e382400481a10f6631bc3cf86c514dd33767298e571bde115c1364cd987d23a9a643c055190e37ec73f8e7902b2041c129845722bd321e02a803502c2321c0938c830f66094c7df845719a736840d08e1e9323056c4c841fb8e1a0cd4379830303f207ec1704cd18ba63b7a667d0e721c636525fdc62f17f533365c386351709332e2578f4e99931744a184cc784b60cd2662c0e501be34c261fcdc91c12353c61f80871b2d1b1624192f88d8711b42c746518d8a19443614cc18ba63aea65fc6830dee3e22477ce591d76174c6cb8e591b9223bc71a4ae185e60bc45704cbd9a8e36fc61f8dfa8037006c2804cbb8cce19dc2544cb7a0321bfc800464d8e1a27e4798864c994f497c19a86450d62329a65ac2e907da40ba659ce431cf2066c70f4caf87e639e2653c6e708ce4ff44bf83fb27fd328e6b18db10342369a650cdbb1b66067c6e74c9f84f240dc1704c9d81c2361a64cc64d29ba020a64bc49d26dd3256028845b010532460d08de495ef18d43148af6991f03ac6d68dc31ba2374c0ad8249126d323607080e71a5d322687d92aa8283041c0a04c8782c23d640934c85889a09b2201cf4f0876100c29c4963808a258a641ce2103423692640cddb18de388263ece7f07e23b5a4c8c1a1132131ee07e850098f305c40a84c778ab60552639c53907f625fa638cdbd04da37e2637c58f0b2214f428b8c6d9132430c88e4c6b82e2163a632c039208d318e0bb80f303e531861a0924c98bf120c28b92bc98bb113c1fc81e498b314f462bc4b125da45ec3d141c7838e425262ac1bd2129314e295922498a30a749e24c4f848a094c1278e8a989744fc470468f8aaa1a3a624c171110d280e166825704690f3638d83cc807f00fc5014b87956a138c26f8b86988f378471281a11af1311662281ab033e06a46b54c4583e206740cd8d6e801b0af40064c43934a078c4fe4c3fa92e028a61ec521091e28fa61dc7470d260c1a61cc1a717ad30de61b848d0912356261bceed091e357261ac1c50ed530ce6cb84b11d6930be125824f1d0930ae227800498533aec1f68ed0984f1c149c84c25944630861a98abc983f0c4460cca0b06a628da515c4150061285e50b83111832282c1dc8a3b0b86289c51a85bb145e17045158a370ade28c260ec59d1429306e1d68a1e942f306460d83ad0b86283c50f8a1d0b8216ec5098a170ade286250dca0f142e28745098a151436137c38f4c1b875a0ecc5114c1998320ec41d689a698330c444d483b71415305e0bf885f1e364214781430ba1461c7418588ce802f005c4a94c15873e3e2a193c70d064d304e08790c08af3057c29f8578824b0574083832102492fa623191548003122422780e909ce211442188211fe2000494a46f18dc21bc42984bd584a600d40b191328cdb) (q (ReplayFast.packedGroup 6 0x3cfa564c5e52ac926a66f6801b0a4a14b40ba812f02223cc439d85db0eba1b0c7208a5f1ce2348a04ccf4f20a5006e04c81130e7626a4385876d20ae1a4417283a30036539423284a90b1e01a44b68ac58eba2b22459c9bd06a6269a04cc5db01311c1e4d684db135518467388d7887fb26fc4da85a91355026617290230ec637b46ea87790e161c1c17290230ec21d743b181130e760e8c3a2861108ca14a42c7837306e205c433e88b301320ff406948b382260e8c3ae87790e161c1c39d87630ec20b9481187450c2214a418b83711e9e2b8c56286cf05c64742308c707003a14e428685c70c22530c1c088b304fa0c0a308c3750c2219f2562c11307461de4385870705ca408c571875d0ec645446f685170e7611947a785290b1e506c1b98f0502e22b146b14a2b8cca19cc251432f865e52f2417c82f13ba0e4450344e589ca397a4d0c2f3134125ae4b58a2b080d2b263838e48865f2b241974a4f949e55645444ad58e76047456a93e09c1b506c70b8f4f1bc525a637786ed12d136c64bf94bc9af338347188db11cad186614a82a50c3132766bc8c9d1b76011481a4e198bb6161a089c5db022538560ba91109c0b2b4c7184dff9b2a381496d4da7993a369c2908e6d1ca21aec7354de9810201f42c64de7a25e42d42c641138226161a5d6d055175a506a00dc01b094937661518f669a2f415468b4dd594be336a4b9c3a512e63e0a089c5db022526064c08e40928325040c04dcf9ce238ca6e3c73b0bf21c94798894186523902113c25f16d1044e08986b3044e250436e86650ce6007c8f3870708125594aaf494185ca1acc39d87790e161a4c785809105323d0c05942a9833e068c6f442278226170c3ae87631b52145c39d87790e16521c17b8b8f0d263c2c0c992930706390415484771c4e45f42348dc3098e4ce4a0d81f115a6089c1f9863c8553350415446df935626cc2cd89b48553044c2e187790e161cec3ae82f72526521c0c986931e162e3c3b18da905520a4c494833983e226f41ac89a485531b7c08985c30ef21c2c39d875d05ee4a4c3498f0b171e521c17287631b521acc28b82a91c2a0ac4958827304de250402884f5060614e2154c38303260aa419c81f1213e4a141138dc11b9d19b68f3866c9b8326ac27189b49b5b26cc4da859d137d35464aa8d509b5317a48a44cfd8bd207b2592ca5f1b5a2c9266dcdc71cc60f8472d4ccd815a02bc7404cb9866a2fba638c08f05d917fe52f85fe92e34a5c66d897097df0dec1d245ff9a4600546168cb902ce17fa089c1130bb651ac3bc4bbb9c32286a5d6c863087600bc11a4ba794be379c50d49e397de33346f389e2970b2e145dd8b8509b62e9a56ac3d303211a864d989bf0b4626aa31bce810165182e4dc89b7136226b430589bc89cb393435d8e5a8933198c35042978c6a18bc5d641138e76176c3ae82970a5a05d424c812f02260bdc3bc4499971e1de214bc5db05ca53943b085170e7637c414b82a105560a6415380910166120c24c85c71a8237040cc8e17088218dc6d489a90e162e3c29c90230a1e31e467e8b451ce237546ec84e518e237fc56a4da9852e0aac6f887610eba36a44d44e17a0aa10026d4c70b290e39ca5a2c1671b510a5e4d4870b052e4154201905287fb0ff4a1742978eba1d846f889a90e16521c3498e73168a176c1729023171e539439d8e17052e1194294858f00fa446c73b942f0b8d0a5e349870b1be21d8439d84a50a7214342e3942f052e39de3498e150562427413980d49c2f26a438594870d262d145c785db0b8e176c71c875d0ec237c473982e5204653943b18563285e0b3450d8de706920d4c70b4e738e764f825a2c70b1be21d7439d81712301297e5a28a5f09be28f2738d20f23d126a62ed8778844f268c4d489b9044e269a6b1cc4f1ac50a5e14b93e90cf937762328ddc8883117c2204e498a521292720c175201138e685a912f0b1d2d461a48b509c670fcc66cc64519b138c61f98cd888031cec431941b08021862713c695095138962c1932a9b7b1f4c0f3463d9cce37e431e87351b79373e6f391b507d6373a70dc5492835386676e83411c39385e54e84df165d385633493fa9bbb148c6ee841a970f2e1c54e440780620c0c2034e0d9b8e46d2702c453089a3b925f7cbfb094218d4317859d17dd37fe2e98dfe9c0305c49314dff82c2491c0038d949b8b0eec0f18e4e98130fcc6e24c058d0646cc38144a198121284602405982c20162381c7032999363e02480470086363a6fec15b126d37be2368fbc9ba7086c88d8dd29bdb179436f4d63990a358a647cbfb03c62b4a04bd255012e034a562cd45158a3b741f58eb8990b323c64246378c6218dc6efcef3088e3baa6e3c3e907de3b0a274c0db09d233126e1c54905ca3cea6dcc5db0dbe16f427b4db78892113c70a4da982c605746d44d899b12067c0cd8e049b1338c40d18dde835b393c6f78d811b6e0d040d68bd69ab301240228e189a8b50bc0f88ad29a8311b4327933900fa300a682d0551a0934de89c939895c7191c5714ac5a85e07c45624cfd8c8a093c6e14cdd8bf255ba647c0eb19f913862708db91b5234dc2278d5889c3058c09187b30f3e323c22784e10156350a647c26d22be011c6f64c8599fa03bc0738d4495bb19147a98add190a039c2728d4495c7) (ReplayFast.packedGroup 6 0x70c0eb90bd02ea1b0c1f08b0f23be158c5dd4bef986e174c0c44bbb92aa39c45dd4a558802161c00d91df16e645441728a54961f353c6af86bb1ab92956564852d0e762504811876703b127ce371944a935726ac71e81a31bd526ae0cf904c911f1acc8a882e50e762b8c90882a328961b8c4f9471fa2a22b8c71c82a305261ad41ea82e71c2e076411c817126a919b64db8dc1137a18d477e464d9ce23bf2270c71f1b91100e02c8c088803138420085871bd2492c2db85bb0806193446b902d0d6a4274183464d80362dcc20085870bba138457085bb283226ac8468ca318e630f461f8d3f1a8e0674699440385aa10062708b730036158c28b864d111e17342db85bb0b0610043858f6b211a100c99c86630d26414c52a866c90db03b497984890b5f21b42d7466d95c219b43834a559f96235c16880290ed61b94a31466d99ee328c93790b907460c746434401911e160c2c285bb0b6e138484684012492235c1688b6905f211f2200cb73003613843268ae119ee223c2dd85830b6e1a8428b81f10ece260413f82a30526389465e84010cd927ce26693f4911f4544172801b09c2293c3858c3a8c9b177432686b51c71138627080d780362dcc6f490a90b0e17742dd85b72496158c4d5908d01ad19b67388b0e81af0f8463c89f9111e035c16c886289c32dcc00d84e10e161d1c331864d13e6350433683e10e4a1d9c6e749f396e6006c2b185b70b76160c201908d20a64ce41f0888f9612223c383466d89c21c2c00d87470cc61dac32686930a2e2dcc6a08b0907c227cc2e38a55211a415422f892d217a1b7c738819b1a7625543364a55803613845b985170e161d1c34986630c9a1dac6a089f316120f8417285630b1e05c4522c0b90dbe066c0f18a9d14f6291454b871514aa196a4f9d32703ae2b64477464d8bba3274172846506d630d4a0f44e196e6138436c86e70dca1c943b389f3193a293c2db85bb211a006c2b1870718f219345f74c7998f20f8264ec5dd22792dce23485d9135329bc2c7471f9bb61aec6eb4523833a366a270ca4f0b0617642ee85bb0b6e006c846871f09c243c44fc86a089c3006c35084e1074e155c7cf852313511386270870d0806414c386840300364ce458483e1111f066c7388e2089c309fc00d89f9190a37c428b873b074a3e7c1b68ab101ae03642948b451b6600a46d38b0910c6313c9548e7103362dcc2708dda8e3f006c2b1876b1fb6198c33886b5111e11f4878871e911f07c4383471f8ac60ac46f78b0907c21c1c0cf819d18f2223c6cd4707935a1c1c4d989b10e3e26e263ccb091b120aa40cf86bb1dbd31ce6c28d7b033a066c6b84c3f8a42122451f4ba79b92148475649ab936626bc2cf89aa95c30a849db49f999c227e46bf81a11bd52b7623485008cdb19b45844ac98bf244eca7849f9833a066c6ba49a98c2230dc2a2498185fe3e7c1d348b99bea361c0d38e288aaf0ea41d38949062217e42ab466d83363872324ccaf1d7518f61f98dbe89c335dc5a2810909c2457c0cd8db68c2334bc71a45ff987e0fcc65e4557a9e227e432444bba01a3dda23ed40b074d0f8679a8e58822737c4724403b8c6a26f200dc03b18f2006c2db9302807700ec564801b0b6e00ec0ba86c3174e33f429681130ec61d743bc82e515c6163c82a847d20ae02e466d8d5107c111f639d89411ac633720d6c66d09aa26040c0409b9292390201dc01b0b6e161c0d6875d003616dc5d381130e76064c04d84bb00760b946dc930920ae1a4425583731be214a204dc1ad00362e9c3ae87630b6e044c01d8ae301350b5e04a866d2661026e2db91510e1640949b98f970d661cec6f8811d03223c8423e809b09aa08d422f8d41223d00ee01d801a85530aa471d819b1c2107ee0fd8e631bea06a471441fb9b7607ec35d8ae1035238b20fdce4f0352388a0d6c01b0b6e06b463c8778835b06b4234801b098e12fc2db8ba703da1d8c0898ae30b1e05c46a081f10a2e506c6a28e050c7906b600d85b71a82006c2db8779174e37c4846811315c60b9428b81ed0eba1d8c359873b035a07ec268941b0c2249ac2668b451be22b8c3bc874512a624a41d182d7063a26a46278dcf0bfd07ee6f8870b05c60b742ab8f790cf609e413a804f03de0e8c9a4830318e607ea0d6c5b70ef207b43b186b30e7606b4268922d1172506c3488add15b239c466c41ad83da07c44d189b50d4a0bc42e981ac98f31db42c34ba78b86006a592c4771e59159e4dc89b1135e26b42b389bc80e319ac0384ac5a9e628aa3afc4a500521072272c5d3280d0f866bc86bb09ca0f8472746a5a36a0fcc67745ff990a1a9464e401b9c32176c00d81130ec6171c1728f27004a4c24935902318f2076200dc5db0b8e17fc00d852b1592129200dc5db0bfe006c17294e50e1a1cec3bc8691094a12a4232841508f6163c034897f158917fe2ed85ff0ebd25c60ad8dd08ebf37b40898da915c62c922ffc01b0e1a34140ba86c3065a0b94811832922a2221c09585251bda145c089873b15c625c43af83d502a21bcc66b9233242e17fa4b8c01b0e1a34140ba86c305ca0ca42c7806d22a2221ca0d812b0a4a37b439d85630eba1bcc2fe897104722e9a682c5db0ec6006c8a48ded02262b8c6a0870d14be34144d4cdcf2369006e00d852b159212944d44d63991e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c81740d799a639e2058ce7f1c8e39bc8b78e4a8133035c05885b70b7617742ec8099080e1d9c39d874d0a561294878938100361d7e4fc88b28e9b2b1417746c59b2a4b6c6ff8dde8cdf37ec1a18e4a880f02c42dd809902ea17642ee85b701ae101c87884a50acf14aca3c440780363f6c9c085630d8908c67ed8c448133026405885b70b76101c87885d90bba035c118908d003627e2118cde90ace13a482a86910c9e383204cc75f0ece101c05885d90bba16ec2db80d70036158c2c28583211a43c44fc8f750a2e43c44de89bf136226b437b90431372026411888ef0e9a03ec6c188628463236c4d082f1015e33344d18083046219ba3afc0b10b6e16ec20390f10bba006c7ed8563211a1b160f8860a8d431aec776451385422602203c0d70162176425284650b6e16ec2ee840708f21d7c92580d30a2511e62528691095211e420e45138b1a05c405885dd0b76006c4fc84e88a1f4e0c4e38395147113a64df89b30b4226ba203c4a51e9e119400d841501324ce473884039abe39fc6ed8b911c8902c60588586864311dc9a441ad87d2396208fd5650a561292058c0d70162171c359873b08061d9ca6f811f02ea5594295852d180606b4515917f0949047ea6f82e501ae02c42e384770d661cec4b584691b86163c0b88321222a127c6f8801d080e143c08f432192d611a42c7817101ae02c42e384c729be100c3b3873b0a262cb44b5846901ae02c42e384c7210e13a439d84030ece537c2c781710a260c8418e8dc300361b1435089a107e63382350c58f02e2421c8a885c708ee1acc00d8f750a2e1cec13f8695197a19f46a090531b5a3d3463c45138dba1bbc37685128643035c05885c70e762cb44b584690b1e05c406b80b10b8e131c843915108ee1acc00d8f7512e6269465186a119c20c8462149a5934a26fc1c9902e92e725cc1d4496b92d6035c05885c708ee1acc00d840322a22b2426a82e51892421c4fc80b101ae006c7ba8dac95931cec8bf8c4705a22b22596ce3922fa2b8a4b5c0b1210e454417280d70b8e11dc00d8f751c4e0c1c8468d410e3e36b2203d14d01224194137840689d313a44b4c0eb191901d64d289bf00ea268a434c04b22fe02344b4440381ae02c400d8f75211a421c4d58dac87e34ed41b5876a816302c41f883d51c710fc600d8fdb0d9e452414dce711cfe0fa477140b1816243dc00d829b02ea163c36190551ce20fc40e28dab07c10fc614d81750b1e415487b8e7101621b0c17290231af10a6e00d915121ee02c42e18517053607140ea83d507e235045d643f1a2a21b3c11d83f0853702c48a8801b1fb61b3c14d86b5207e070c7388c7d1d810a6e00d8fdb0805032634a82b2816343dc8a880d70e760324295852d0a4a28ac6f193b5094a371c4a08767053602c41508027011a2cd4596429b8e76032429680d721ee14ac51589410ece006c2928dc702ea1b0c17290231965032606b801b1eea21a437380c91c7242e41d383a505360cd216fcd5f1bb639fc3f18e448193035c43487250b8611043b387650dca1b9ca6f915100363dd4627903f03a6032408f896b04ea0b7c7928cb8989f21a439287670807454411d801b0d9e43dc58480d70b86110417285170906408c1f08d130806311c58787e31ce2376a201c6cf07c22c2428b8ad11b1e313c2014869a1ee537c8a885c30036035c7ba873b264e32d40eb83d31c720e9c1d28ac9260e1c346a08bad088208ec434830312d60c543794cb5a292006c7ed86cf264e43dc71c8cb39b9e0f8264cce211c121aec70f4c9384de0ac2568cccf15a10fc61f083f119263b046e48e8d02c2091c6a54c938d7631f2648c06b12d5321e08080f9228930fe75d8e971c3e3684070815d001930d6709833f1c0522e645c8c35033a324261acd7d033635ca5c0c2451d1d0fc673c8ed107e23aea3a6c0fb19311a866cc8e0b0803069c71b40d78802006c3508b810e9a1a4c6f4924b060e035a5c0c6a105a929166d08e43034e387a350cb810802006c9368a450b6e17743508c35211a30fa63ccc8310c639c261fc9ab187e31ce16888d6987f338461dc3ef297530d600d8c09996a40bc1f78e58970316ec522c4010036223e9368a4e8e3f0f84584819b1966184435d8e208803006c2008175148a1c7c6f4924b20760b5482e83068e3f223c20085250a5a371c2ee85b70e3e4e0400d873b0ac62e047b587070cca25043b389aa970329144478583080214942968dc71e122b842ee85b70b9a1c7c9c0801b0e76158c3838e7113c61d9c4c0894104fe30c46498c7f1e9632a24d5c9ab1c5e37ec0d48e6893c70aa47338df9035238ba447ca4508021c7c0ba858f1f62300ca6f93810a5a2dcc00d873b15c638e415186b50e8e171c44781ad0ece07c41fe471f948a2dcc20085c30b7605d42c79055088a1b0c172852d00361cec5718e3905420a8c99386b507aa1d1c37191df20461c7c5c089e31d3239147108d5f1dfa39fc12292e8948b10040ba873b148a11b4322858d163a1c9452ac52d1281291606b8a450bba2dcc00d94f1080216ec9c085b70e7614b452a85250a5a158c6e3870694ab31e43b38940948b006c5b9840102ea1b0c5848587149e14b43a3869314aa4e041728563283e29141f04a55949e10042c3852d00361d1c34981750b1e41545b985c314aa) (ReplayFast.packedGroup 6 0x22f40cc84e1114e148435049a18b7e4c0c0dc94e711de11e461b81990a92073c18289a0935b0fcc44749a995b2269652f8eba93433aec6198d1092e73aa41a08e08835b0c140d68ea88fbb185c3ee496981ee5392492c7270eed1d0e3a1877892231cf484c48ef8b821dda45ec5bf29cd229e0e785848d433bc43508eac8023022c00847359b923aa439a8e08911f362c87e8d468c173aec71a8e591b92330408480ed248d17fe0479309073e065a08dc11b05e617fa2c2c3e10c16174c2c247ab87c22c2456888ef09c232bc8f185d312211e2e07487aa8cf30cb44a089490cce19e4a8345859bae3b7c39a8e1e88f3119423c94188793138461e8b0e84072d54854820319210f061e4858517060f045b7458587922c4214bc2970b091d367c08f870c090dde1bb8b768e0f27b48c589ee8d9f1a54252915b24be0ac2361c2f105e62b7a34bc2fb05f2020a338c9bf138226f43418af0894728ac4a086670cee128a10fc25b043d18668c486c0865f1a0434389d4843f0cbc10f4585976a2ec2294cb3122e1149608085e729c913a62368f0886d70dac2c3429b948a0a6a203c3a7074a0a9c19a43f194a6298c2d08a5686fb038c0778d9685370a6c61f432b81ca029216bcaf713a90ad623489a88453039c0748eba823f047c38583a4823f0df41d2411b92d23312058c16102b636ba04cc453089a3ba203acc371bae3bd4776816324c9006e39d809900ea043c00d811f011e02c488b8175021e04bc04782e529be559431b9309189a4ed4334811b20d64b0a08fc01b00ea05d408f858d26c21d3208fc52b124a047a00dc09900ea043c00d808f220e0b94058c5bb0321006e04c807502ea44445b9809900ea043c0ba801b0b6e300c79085c30d66043c39d892d05ae064200dc01b0162479c3c585f91ce234aa058c0b10e4a191405887250ece1d9437380750132043c15a832b220a08a2195c01b0b76223a15ac0750132043c0ba873b025e0ad42dd819103264cc4835839d0d2d0ad604c8075134a05d4087812f16e64a5c00d856312e60e8452740b1813201d4292873b0a5a1bcc4a082b50b7602c4180c94903250ad603a85250a5a2dcc04c817500361cec17291510b1e1b0c2e39055039e06e4993876b0cc619c419582b506020f8456c8cc117f63b02195c32b1ba50dde24684891a850a6e70f83431d2d02d68658e60816301d48e68098812b0cac12e911a80eb026400d873b012a01d40e6934b21e216dc8a8917f159227ca03ac01b013201d40588095016a430208dc695117902d6236802d1a8200643c540b1839e16ec7ed86ce80eb026404a80750162492c98440b180360ddc28b80750bb217742e68099012a023c94b91d50c1501d605a83770bb217742db829b0132025494b801b0d2a38340c98c1500ea02c4a4588a71bcd02c64b584e880eb023c0c8811b032630549b980af0bb217742e685850b064a6c6f88517011e4a5c39d870707e2522c86a82cb1a160be43b38529016239c46418074816b0ddc2ec85dd0b9a026404a808f252e101c9e280b50036492c28b860b95a20f84270896b254a3262203c01b0132025414d8377080e41ec2ee873b0c16345ca0d88630c323022305c01b013202541bb85b7053617642ee92970ac6182c883470787c22b44270896b254a2b4c710460b81f625ac305440781320254203924b220d101e1bb851700363f6c2ee85cd0536026494b83f192ba2b4c6d28e7f1c42376c06f92a486ef0a6c04a80990b0e37c41bb908b07e211a48a986b30e0e4e921f8c3f10ed20a6c1bb908b0b0e006c7ba8df122a20b9404c92970b8e41ec26a845f193a1c1c183832f080e0f844b58c290ba62b02383c6951e8a064a1f8c58706ee006c14d8099252e158c7ed83f10812119464e895d15a62b2c73f85d31df919be23284f52522135214dc099039e06e400d8fdb05350dde04c82e5220e025604c837726960734383801b012a1d9c33785b7032640e41b788a68cdf1cec3378586812b02641bb81cd003602542db819326e6268204ac09906ee4d2c383801b039a02542c382e522a2422c7ba80d11c4e064c9b988a70432249a3a6c46509490dde4d6870701321d342db85d91f2e1294954846526721d342db89ad01323e5c95485d90e0e12940c989a5252e1cec9d98ae30ece0dda571d41b0036158c4ae860a8e9b006c04c87070b0e26b40c98f75134a4a5c6d6895d06de0f4471c874c9363320c73f437786ee044a4d6c5bb0036026494b8199039e3f6c2c385170d9e39c47718e210e6a376a3c5c46d26711c1e38380990f1616ec0c9478b81321c1c8fa801b01321c1c527858707ce1c2c3a386630f161daa4d2c1b90bba421a4d1ce0903463aa23a4cd47091a39e2383c7490bba16ec2db8b7301324a5c2b193731f2e4aa44d1836f07a24dac81c89e10e0e33dc00d82f11ad20bfc6f38c3b04fe145c65e49a38e9216ec04c93730bba16dc94b801b0ac63f6c4d0895d0e0d26867ed8fc7025240e403c86b504ee367a3a4c0990e92006c2c38f9713420dbc44749a1a8961b643c5c6e50f160daa3a4c01b0132073c7ed92970b8606e45b986cf0b0e158c527870b0e9225ce5718b0f17760f824b5c3e1190635a435d80d691b70fa4754474da05e0fb46b4466f82260ddc0c9400d9cb2362c3378dfb001a392a203c3e11982)) (q (ReplayFast.packedGroup 6 0x32646898b0f12aa0114083947b1d76094477e429ba152191412c8666807741dca0c93dd0d4213841e48521220e1c7c4d7400d855216042bf801d029607b4065800d02360f842708c99087231bc647803b0346064c1b78ee2823742a416f8644801b0aa428585810afe145c00e814b0196120c006896503260dbc08d8d410b95046e0f683e109c2326488e8c6f0f6625ac0d189a305e61e7c8bf923b1aad003600e814b03da046c01d90a90c8a09645a287290aae1b3c87889f915a20a6c4da85d3001900ee38f803a855300740a581ed01964c0c08dcf751341032e0a5801d0196293c08d846902ea1644296814b0552259439a42a9823611a40ba8591029600740f6840309de0aa4309864516aa3e8a309c4af0a7a10e47388d2d1c4239fc722917f09472fac6d242a98a560aa2201c11b08d205d42c8852b22a60aa620181fa82370aa400e814b03da032c52784a30c261604234811b032618c44ae803a8c630dd44b480f7099222147d093a3124d00ee4db803b1901184e15484a30296007483d811a89471914854913905bf09647d1411b83da142c2c08469023644548a9853908721b6c738917f1cfe320c640411b83da120c28b87e305be39c421c896902350aa60a5801d2606032e39c8469019605d42c881fb8a962952065c46903da032c28585811eea1c2c27b8add0a7201e407b841b0c9e3e5c21c8e71295a3202065c1ed29ce4f7421c83051ce2131c4d840759c3e375c0838074803b052c0f6801d0eee1de417b81fb1be2482c2de854d0196128c8e640cb9be2007c20485f90c8a19cc33a86ef0cca0e041d1812b065a0aa40f880cb12d2243c4c98a5f191e1d52154c5f90c8a2b4ca978d0683f700743bc82f70eee052c0f685f90c8a41dc2de94e7158a337405c8059991e22f200ec7771a821ddc0a5891103da007449287631c3616f42c0850b0a2e1c9c39d87431282182c29c861328e207ec6c482a901d6094435d86311942356413680591bc9025e0f687430ef2182c3a28096924b1ddc393801d029607b43a187790e8a1d8c2de85470c16025e83b873b29461d8404b81f092232444285801d029607b43bb87430e4e182c2de87770e4e1cec2c089690ec651c40f849119a1e539a00ec14b1222142c2b187770e861cec39386eb1282007420489bd136e196c38b89a69223052c18248f981d230aa3acc69b0eb114de22485368e0f058438348ef84ae3e4a344c689196d15e62258578890b1a1424248a582b623e23dac0431149090612090fe895b0564256452981f214a20a0c15902811eae2f287b48007057c00146fd8e7a53620bec0e502f914de0748536817b1bf405e470781ca4bba333c729130d19265de84db175501be6c9806f1ada068c6c0463d8e3e1922305c9110325128e1ce819287cf0ec4a474305935e07ce4d985991369052e33381f307ce152c333814b0a5a14ac47784a3149e1ce43378940829707cc89a814b11de2494333857f0b02145c0cc87070c160664182863d03a231bc1f98dfa8e0f052c47789250cce15fc2b189a50332145c30587ab0a16191432785c10e5209642ab8f390e0d269649286670afe142c28b88ef03e6052c7ba870b0e8e14e4155936500f242a43d543e78afe0f9a333d077204623bc0f9866713434f741f0940f0ba632bc660492583e6199e23483e78b7e454a1d0c17521a20e849f341f38cce293c0f983e711de14b439c866f0e6919261f08b09161e059c5f78648917b348c4aa8c3087cf199c1f38b8c914f476ca148da28cdf1b745ba43e7a84e0f9c2df81f302ea4d9c39c86670a960bbc9198a5f1491199e1f381f302ea1294232852b0b210f9e45e866703e60f9c2958779266a29742968ba90e69199e0f984692665100e333867709550f9e2348739266614b42958f7514ba24944a041f3880623bc1f388a70afe4cbc2c081f300f203cc527857f0b02142c0cc870b0e8e14e4854866309ea19bc2708a5f18de152c2a6861d1ce23872453c40311de0f9c28b814b0906229c811807901b642a45848b0f09c20224052879d0f62058c88548a7a66a100e2e085bf02960f9c2bf88ef114e100c52f89a103ae1a924d0c14b07ce15fc47788a70806142c527870b0a72106c01487470d26065c4d083cf1351268628b811f07b2329c3d544038a16145c24184a51eea10543f18caf0d76100c36786450e52155a453c5c1029623bc1f388a7117b16fc27b48a78a2e06642b184830fc6229c25789ad019e1c1e18282f107561c1c4f348a78fc625a42a6811a8fc739646a78dc90fc638d22ffc9db0b0b0d4c4e243e7a60622f44778479094a4f741e486a08407040427f41978a9a07620a5c1cd029623bc1f381970e163dd43a382ab2711065e2df83e7011e052c2bf858122a6080c08791171e8214b40cb839b016e101e2a584a284070f9c5279135029615fc1f3915307ce023c891814b0afe1604285851711de066494b854b0a92073c2ab8407054e0a64057818b040616121f3c5bf11de17fc0a5870b0e8e199439c83e70e6b152c4a043e7829615fc47785ff1eea1c2c2858539083613dc3a386930cc626941f3836f1ef22b6233cce71190117fe0a585810a1623bc2a581b90bfe3d042968d670cf117fe0dc81cf252e145c0cc811b0e69052e70a88ef20ee268498185ff27ba00b40a590232766) (ReplayFast.packedGroup 6 0x1bd41bb859b070b0e145cd835916410e161d9871b0a121d5c467838b061a0e14369438b8b322c7a1bbc37707162ce41ac8be487170ecc1c5830d070a0d6432a8bca87171694599437797420d645914373a8da02c219cc73712410c6e18d8b26864f2cf418dc38b13a90c162708c0084df09bc01841fd9df639f42e78e7881630c6c18280b12606293ca1d8775064e17244e98a9b235a0f3c0fe8ec6864f398434a82711daa05a4241873d0b92171449484af1f42366426284cf01be3b448a28ecd1fca02b429f88c31c1607241bf431b860a02c45278a9f072a0e4c4e98a89154227f453d8a9b27861424a27817b152e234c46788791f36165c23784751f06296435b86af13ca24f454c430b88ea21849b44305860a02c418585c90b3a0e541c989d105fa27ea185ca8515262afc28480b10eea17245fc8ab70636281c510830b15510c6e9d689e105e20bf417f8e590ba23afa17ed3c3039e41aa150c8670b2d02c6150830505420bf45428773016215ac1f78e7c860b1dcc15442fd85421674516877307120aa676a82a38ba23982150d449153e28bc54e86f715420ecc3ac8a9a852726dc4de862b137107f6a218aa0839727d42cd89fa832f29340a5c59b1521046e2a282eb28a9044e5dc84d9177d02c67e08a908157007c24784891859025e0cc89f9098e172a03ac31b03fa324a02cc01f08a6111c68c403b86a60d64589400d801a00ec2fc801f081201d48e384e9012e17045158ae100b232a41bb829680b3007c2048a2b0bf2016204bc77709dd01d60068469127e16f40068469127e455401d867300ea13243bb949280eb1dd4277403b801a0f740558739007601d42bf850b0b021c2c8e380970e8e046c33186690d2615342a585490b7e10e426a82ff1282182c738867905a2278a04bcd0f007501d601d85bd007602ac39c83dd001a158c3bb80b10c260a848be9419186e294452390d9149900ee055873907ba00342a3854d0a9601d42e0803b0afe1c2c52a85391eaa182c8e3809714be044c3a287610dbe22e407a902d2645044e52f932b083619b40148fcb1171025e39c84150d223dd415487632982456c254893508f625fc7e58338807701d42e0854d01561ce41ee800d238e00ec83b80b10c260a8c149839f0d6a19f40c9925514be22e4182403b801a02ac2a580750b82151c39c83dd0d220aa4a60803b0ec6025c18240758a92152c05583dd001a158c03a857f0e161ddc3a38f752656198c0a5861d0c9901d62a4854b0a9a02ac39c83dd001a0ba417783c905420e7c0cb877708f2044c03a41978eee00ea0a5cb8709c243645c24113970e138417e890b170902ae00680ab0226052c981857f0a1616043bc81cb064e012c2a584d3099a065c34b83a912920e9a193c1cb01561de42de800d0226052c1c1854d0b51072e05585bd001a044c86f80ab0ef216f4006811302960e0c2a6907b13f219c20cbc2ff0aae3762089c5bf01570034981857f0b02044c19381130a96153400691c70ef20f74055895d0ef20ff42e5876b0a264512055c11320f6044c2a6800d238e1de44fc83fd26061de42a6800d238e044c2a4854b07ba14f424185cb0e7626042898a5504fe02aa089c5490a9600348e393030ef216042bf85c1022649240eb812916d211f417c862305460dca089c54b001a471c98183dd022618c40cb8a4f0a1645140e5870d12920e9c1518e270cee4f82089c00d074a044c52743a5854255141e783a68227120c0e785490a96153400691c726061de41ee853d1976295408980ab06da515a193c04b18e649247e4832686e7155c35c934c839716040e583a51e820dcc2a58112879302c4006432791ae1a5c23e42a98d6a55148a2414b82ee3ee2058c64720ee3f442c840ab93f233dc0a580b107920aa43cc81e701560c9a270c4e10c92137c5c44631a91644d40cb4613a16a44bc2c840ab9a9a02ac22484df1a7234f40fd8d3487bb0034234893f22aa11dc1ee85bd09921ddc2349492858f0b1c169867c8993191c95890b487bb15340068469127e0e0c1ee85bd0eea13248c880b70b53257433843dd801a11a449f83dd0b7a1dd21eed335001a11a449f810311de3e8c2a684af0a7a13241ee84e920f639c4251ce211cfe128c72244c9801a11a42df893e87bb0b441ee84c924de4c822abcd09195913be2fc8e71115913862718648880f409c15d82bf1b21100e3de889887c311245e343c981623fec3dc8cdf027e22640858db487430fe4223842e864f38fc9598d5a83fb0c9c0fe42df87e6236a154c7cf0fa21ee47f882a925f2077c6ba42a99a72226469e429b8eb610ba0a5cdbf1a8e38bc0a58dfa83f7226421587be83bf1f3c3e887b91fe24a3409f414b91322614959401d82162292006c01d001a17e40a5864529e1052e006801f081200740a5846903be07ec52e932e83bf19bc00f85f919ce32ac456825100c22ff456984a103be169c2d489370a92346a0fdc0f9283d032e30e8e70816f131c4b4400d8a9a003201dcf7508f21292006c03b149e00ec00680cb029607b400e873903f605d483b911107424d9ca0c863c80770034065801d007614ac296840680774c0c7ba865d21a100360068a4f001a032c0a581ed003a052c01d85170afe142c38587470a72198c349841b09ea00a4016802f016e321414d83e109c2))) (q (q (ReplayFast.packedGroup 6 0x18403680210a2e013400a86df00a2013c00f840918fe34640ad80590906297420f8936843b0a6c3c1406d80c201a403682971be21644446406180c22c742138ca880c3109c030801f08120bdc5158a5d01fa08742348483052e0d740ba95650b22020c28b823f163a479c2a68d191bfa31fa1aec01f1be242442c8950b02e2319c63f892b12450bde2138058856317e44534059843a0a5c1ae85171be20ac458e8ca900c2559400f82f71862123c4788d2b0f56479c2a68ce300b231fc127897085ef0bdc9b142b1852e16ac654821d2a16097400f8ca50912543c14b86750cca169ca8682b1139116ae00f8b1d1a461224ab045a7a9ee02e417bc2f7149d0d7610e82972122542c65483251a462e3433787ab1e7d0c962e9940e843b0a5c00f84090dd2199436e84d9064a503c1ae8a5d0b56169c2cc851b0bfa17ec785821d2a2a2a2a2fdc5f917ea2f243158bf08b571ba426c91db06490d7614b85f90dd213644538325963a0a5c6548743281d0a5e14b866f0bbe0a5c33785db003e102451582970bf2191439f85cd0dd213641928ca91a4e348c28d816909122e4c4b0835d10d90c9637484d9003e102451591db17fe146c2d54297864a176414b42ad97fe22b214bc3250bf217ec14b949b0afa1b8a14bcb1d003e10245158297195232942448bfe852f018458e801f064a176c15685170ee6173400f84091a1a28ac2fc8d2b1a4a0a5c39a42ad864a176c00f840914560ab44564735803e17e42448735175e2ecc422953d10421fec68c46e3803e10243714735891213aa2d5c4891a3d0c9619285df0e690ab62fc84a123b60ab42d585a1173d1cd600f84091456229238fc6e909b2007c38f8860864b17b419286e909b2221491289e90e69229637484d905a91cd637484d90bf219142138735132e263a446cbf30dbe014402685f911fe2464484890d0c56265a442d579003e10246348861a3b622b23f1c9ab11651dce2448d248e3f146c69445fd8e3e007a10ec5fd054e0cb410e4759820a05423aacaa9071228c23a1c5d11a4d1cd653391db132d1c7e28d8bc28e13156c0a94705aa42477a377c51b17991bb61dc8a108dc728ac16a4021804201a409846df80da4c2a36dceaf0a7e381a2aac55d0aaa2522369ca6f03f91b3e0e7907a8d73131c27b46af868230d2351d35b253114d618185348357433c3b190cc834b06ac0d2819f1afd1a8683681f08d3f4544172830703591a5e0808f3a8d133a541a18e128cf33dd433c44c59daa173c7684217898a080a013c027042d19e6385904a8cef003400d467181fe07aa288c511070119b612582531d1119a60ea81ac86f354441bc4651893a4af22b0c01d1c6d14162828eba880f101c7548e8d0582365a282ceb51b2e3ab462b8e3489ff094c5c043c18ac213d429842378c2e08da182c30507822d241a98b068557142c2b0429985320aac33e4003808a000a089cb290766044a01dc65100762d42261c0f709850a3e1478617222510f6017802b087a01fc09744c3898613fa182c3b30a09044e08983048ccf11543c944ff88ba13fa32acb1706a62cea328c03b165d19361a4835916c1005e34880168c9329bc99e411b8a12046a31ec2eb15d912de1de91ab1eca4012110c6a3085220f444184b704422ab2318c6b105c5188e5b28bf688df468c36080a108de51da0e6c275039912862508c068a0b0ef457d430d8a0a1cdc186870921d518761d7869e8c27142423a8b411119182e28690808b53038c78390e4802f11dc00b45578c6a429a26cc6e309b1151e3178cbe8a8b135c328451388121a2227ec7851205026e39e809a89df0e7ca6b44e9925e3b1a270c245049e3a32147c461051e2d5226cc6dd0dde1bb4546447988f238ac73281a91bed1356044808b1a69134e2338b54899b227401492e28993042498293ee835738bc6c581ab1cd112a600891bd24ed11ee1a0895a88f3383c6b24415810e32221fec303210200c21eec1071f490f2631a8942874f159454143a5874a29ca10fc29d043d0e962b58a66870b03f41c293628717276c2b589ce870b419489343778dca14c2065c6270195031e0638a828637332418d8e5286e71c6c19cc71d14250c9e341868713b90c6e2e78e5485c303f4883411389c2044a0f7c1ef0b9e174473141ef9db6174c73241cd84660b820c5c35316d904d633582e0816302c436e86651e161bb437786e90dc62a3498140b18162503a08dc69b09fa165a058c0b10636062ca5c86910d2619ac2e4832702360dcc5ef411b826a046c72e81cd0395046e0f7940505fe27840e5811b039a3a720f7c1cf2712174c0e581cd1aa63b3c6e58ec5187a0fac7648be91d39073619c83912845062e2e481ef0cd61c2c82b85c503162b5c3a7897506fe075c2988535063213d40978a6f1259062e0c6818b03de1c2c82b85c5039e073498a91d300620c0c7f08535125a29bc7a043738aca51d219cd37713ed0c9e56b81cf26290c6e0588373064e0c6c19c859916360d645be433996fe0d4c5a1431b86360ce42cc8a7686732f3c2d2833917490c6e18d83398d2252e218dc3a506360c9e386943e86370c9c18d859b17162e5c382838486370ecc38d85090b361d5c46888cf100e0c6c19c838a864f0c9c1bb8be2864f0ecc38d8757119e201c1938377966e0dda1d2d4d7171e) (ReplayFast.packedGroup 6 0x4abc92d87230a7a042c069815b1b1a1f443e387cf0f8a3fec2b18ce919ca4d1404588ed24ee3ad42a081830d5609a4257845f1e9e10ec427884b061e3ab41fb8891115612242278601081d0f1609c81d712e5061e72c815b0bb23aec6c687cf0f8a173471a80ed24b624846a78011030e365c21590f10b76075c75483c50c4510ae2dc8353159d0f7628b8ebf0a363ab49128e090aa63afc29e85b10b6a108475d85ed08aa0f749b68eb51c6a042c06687bb0f7e3fc42158d97165643c40428d4f04524ad22a9c1990aa64254704455381a639649b68199027235bc2d8955b16550f762f08ebb08aa156c704853d0b9a0f742a98dc887bb14741ee45538bc23aec22a855b1c12154c2ac85b50a7a17346758173060238d4106851717b6156438686a886030c04a4244218b6a16c429e85cd0bc23964210805f0d9e382495789268843178472c80d30842353c878892d1b2e372406f925c8843178472c816901a61734072841d114e079c71a85170fa24d2c7f88d9725f2120c210492d8b9a0b7c8788e351b2e037c95787051c1124ae2e8892b1a9e127416f8e350c223ad4225853f247a145c210492b883a249e16f8e34883b05a406985d101ca079c3e8841d1d5a1ebc3e787b921b637243828e0902164abc930853d1d6a184625f8f4e883b114428d927885bf107416f40d381a6076c308841d13451e4e33e8d4e81a7078c0cc88b11d7e249c29e855b1d6a42546e480351252112c024892301a614743c9492981da039406f8ebb1a9e4b946cb40d38332034c1298ec127be0532493c0d303320552367c45108963ab475a83fb221110760ed86cf1811034e4588ebf033200b40128105021a045471a819d033e365c754892701a6131c2688ebb1d6a1754024892902a6372475f807f00ee034416c84e124ea145c20e9488925316c4a0740d3822a38d40ce8d97021a372401288b11d7e0664069807701ee3aec2ea845502a614f492c492781b603b406984c71d75248e0ad81611c1242546e441258cfa365a013c0270bc23aea013c07d0b9a05bc70481771d7e05cc6e4815701f2365c1be8455004e3ad4619853f03f635bc37d84831245009e75f8dc90a3a11541be80351c1201544938e85125212b4092831d1d423cbc1538026925311543d98fbf09c2094c1478ec0924f041c89283232905208e0dc8f2884db0564083826d024608fc3d987b712ce3254411885d1d823ab4209863b179924960dc85ac924714740264921891a062247fc51d0ae90c3604581070f9e1f447fd87b90f8a1ebc91f88990306002488e872306190d160858345027900662d980189193095c47f4819832627e2162c389299a231c45f88c90fee3c6c40c82c4923711a42f285909223041c2908122823304640aa46eb8a161c2c375417d890a05f21b3cf1b02fe0ec41b38c168d3329341a98a0c8a8f1a642a3490f85e627220bec69b0d0e0e1c133829705e641d449d86c107ea092c22b816702f9236637b87130dad0f261e488d8921b52a4780890c836f06dc9e1490d83c64f4244ac5f10c6a2252485c3b103c62b1a484c509182d23fe88c89d691df1a343a048db8e363e342848ba291af0d644ff449ba01e287a137c27304dd125624d84950ca910ae07184b10855230ea068a3a917b4aa476648b986a62a0a456d5311475229e0728b98914b28141a989f0911b287c442c349140921d64fa8349141921b6888894a8f132abc50f8a3714c21e24541486186a6283a2aac3db1c79005600a85548d470054351480f802a402204dc01501350e1600a8384858f00541634075802a01d2180c01506011fee00a8dd88fdb005456a47ab802a39023b9c015193d0b3e00a82ce8e8700544074735802a4b2a38fc01512a50a4600a82908dd700543754181802a0602177c01505dd1bf600a86fc8e3b00549984701802a3eca379c01522f90b6e00a82da8dd300549ad46e3802a2522048c015012112f600a84bc8593005416446df802a4a9a36ec01524e5047600a811c8d53005494c46a1802a42aa08cc015023119f600a917e8ceb00548a14673802a449a337c0151e79199600a8f548cab005433e464d802a1bca288c70d06221442325c3f9085d192600a873d20d645f41ef45fd877a467a2fdc7130e3a287a2fcc129035917a6663938e8b571a841c045a790e64bfa2b8c277281505e67d5895c825b04b40bc44d9821e3c8225bc0150e7a252480444279f3e27820d7c3b7035d107e9df8a74882b4efc539439f8766282a19ccf8129a20ce21aed4a717c10bde38086d68533005414c9410834b0eac0d242b18c9a1952156c6a9096d085e2f0821683570e7c0d5429b81ba105200fc15d003d0a5e1c387ec839b1ac40e640ab8bce4642002c44f000901b6224857080c305a448d405982c221d2026c0e312b100862258962803f091468a4015809a008400a801f081219cc33286dd00b23c2c89a9335229212ac055800d1495016600a804d266a008400f84091456293a026c021002a1ba426c9303228e17e44a2864b0cde07b43bb804d056219246938d230b9e503a026c01f081228ac52e85c322a500860108015003e102451585eb0bce1c7a010c015003e00842f485e70ee60ab2010c015114a178c33740158bf2018402780510dbe0054a8c890c802b01842fc801512122464315890c802b)) (q (ReplayFast.packedGroup 6 0x3dd4a05847d0a1e3a820fdc549000208644cd87a7080637220d9c1c31d760df40258e090372365c0cc80011d6a1414136844903f606ca18fc46908ca117c28242df9a62020c74682dd058224ca0c3c04b1c12042c06687bb0f5e0004aab90db1b91029e0fc92c68103029c040807900023cec0008cc1281d020604080a7830e3962040c0a702ce38d416f8eb500f202040cc800106b6365c18f85011d750d6e1f481d71d510c7e6c68ffd25d9029e0dc80a685bf0b7c180c04b0cd10b7e75a81870332120c704815d1cb2029c71a82df1b2e075c0d642df9c1208fc00080df05be00745f59467255e1eec2578cc10b323fc449b876f1d5a2edc6a742df9c12042c024823f000214f429f8ebf15e6145c49b8ead078a14ac3d68dc91ff623dc21290e484db070c61942298a921842104c1d51c1106ce4208dc8830f00044a24165898e24120a7d15d1055012e0df800f83da00060008e09001e053c75f81691cb205940258dc8829f003c2ee81671cb1029e16f8e58801f029c72c8927001e3afc2ec80a71cb2034c0078ebf000238242e68ebb01da24846c6854d1a9e1f3c3e887d51ff61f1c4238187095e053c0ea81d31d52365c619836325523d3c15c82c1005e0fdc7568e8d09120c7c227840f046e13ac31c8ec0829f12bc0b8814f21e200b49548c32830f029c72c80d31d7636343e78ffb0b9a24846a780ed0002382467590e51b2e074c33e40a7801e029a025c1bf2129003e0008e09001e1c146e4402788d62d52007c00f21b638d40138001000a3822013c00f0a3a00d42b180011c12173472c85ed01a64dc449486cf024e001c01392db0fa60d6ca64400f800238242e687af0fa2003c72c8929004d003e0078d4f0a3a17343db885d26863b043d987df000238240b780f90096061c235898316aa08fc12e8e8d1d0a011c191924121ae3ab413f849d26c9061e0008e0902de17343db885d1d7611540df88ff0a7a054a025c00f1a9e00047048ceb0bc23aec36e837c801f1ebc3e8800f030e039402541878b9a009c025c5e11cb1009e06981e6801f1edc42e87b30f3e158c0008e090b9a3aec2f68455091a05bc47f899f0a7a35aa002c115036641e2000c1870bc23aec675800106fa08a40e18792800317342f080010bba3afc0138dc9000a003c7568ebb08aa05cc71a82091d6a09b428b83dd0602104c6a78033011214dc0528d970f3a1e8402580f310ae4d4c4248579047e13ac31f8bd11d81104e28b817301f204dc9f3905d131d0c06241848d0a52353a136c45502be38d4085813919d63e940cc8d6f04da12343c9426d88aa15d442a8ff11fca12bc8788b2b1a9e021405242098b9a178400085dd1d7e009c6e48005001e3ab475d84551c6a042c09c820904da3e940cc8d6f09a24b845958d4f010a4ad2136c45b07f63afc22a8e350b9a145c1ee92bd24a610ec2418d971ade12bc2d442098b9a178400085dd1d7e009c6e48005001e3ab475d845502be38d43ce879910ae3fec2ba83dd0431003e75d845502be38d408581390a364ca47d28575001e0fe46b788551d6a4b847f88d4f04524a52002cebb08aa057c71a853d0a7e3ad41048d4f0452022424680a50f321e847fd88490432139c2758ead095e146c0f2800507ee4dd476042098a7e3ad471a813901f24b846cb837d1ade0824241848909ea3ab2104c53f1d6a14f422a815f02e601142d484af1e9e3ab428d820912ce3b04129804502be00e422a872d1fd10826040823f08760fdc63240278412000471a81590216178475d85cd02461eb43d98ffb0f3e177475f845524ae14f429f8eb504323ab4244899f1a9e03e4970837d004e09b210cd2451e9e365c1be81b5895e49da000c5e11d7608640da8d970002104c6e44001883a06d46cb821900023ab42f08ebb0b9a4db488b85271d7e37cc4928d4f091a013475a8f4f0ab20c0220ec5e11d7606d41be8d970432000475680450b9a12bc20e8dc926da445c29385b11d7e37cc1808c1302be11546a78033091a01349d58eb5119a186c270441d8bc23aec0da8d970432104e0ac8107084106d610c85e11d76173467580f3036a1cd49878d4f095e4c641148dc902b2041c2098eb50892123427394130245104e268930e8433145c9b68dc904131474053c5dd1d7d000620480a7174e029c6e4810702b2178475d85cd19d610ac10487350002353a104c5e11d76029c6e48159020e10ac20e844f007201142e6837d09ce4eac4228843047e1ec441084ad0826103418e8209001e3a148ac8218885712bc9878d970843081c10ccd4f004e208a103d10d25f5029e2f08ebb083a102402285cd02e64db408794850a2e1c342ee81b921ea3afc8278c1326e614340af8f211a9e365c1be804d1d6a029c257843b00f64c62053c44f0072139c9d58845108608fc4108ff10826029c103827f04323a1220ec48309161bec6a741879cb2061c2ec841d1d7e3ab4210892a830f061c2f6441d807239640ad80d3008a17342ec8ebf0a36114420e8d9701be079c96d87d310ae2f3416f8e3506aa496a20ec5d91d7e39642e68ceb2696131c71a841d247a353c29e853f23d63ad49ae845d0d62132c951867524d50f1628b852b223a37220c3ce59124e3964069815b1d7603b42e68ceb02f6248492d81871a9e16542c9842b1b2e0f1433e442b81da) (q (ReplayFast.packedGroup 6 0x26c34887450c8a07f435c80970526128a04dc3df0b961c7c23b806b83960d640cb40698cd65132011c02328d9019e28583c08047008c13e85cb08fe00a418c8ad70a161c2c39c806716d6133c2a486550e8a19e2011cf73062e0c6437385cb0a16008c018843528da019e373850b0e160db40f6877700ce162c2a6800d135626ea033c09b2ad5008e385806b00ce01a425b8022823f0bfc00041138d360ecc0be8f9081a711cc08d40bb8db20dda05bcc4b0245004616c81f92091003e7ed84408003000472c8011001d00060008926809f1e7405b87bd009d02de3ce87b106925502000c0b70022034c00081f2816f004467580b701ca037c08f40b78022034c00089b501763afc08980011982559405d8ebf022605d4092852b1d5a02dc6cb808b0022248c069853d0a9a15247048eb5021604fc87983f9088e1eec2cd9006824b02ec75f800114d6552c66040b7822602dc75d80bb1d7e004449180d3000233044908a6b1a9e14ac8788ead095e113c2449002816f02ec75f8001016d044e0698dc902124a0c92387ad1ff61f14089411f824a353a089c0bb1d7e034c0088001198211a40b28d970116253c0c182b9075e0d841eb8ea88177034c0088001009717444da4011809606b400881d71b2d02063e781e680e31f0c00e401180963964493811f036638240258e59027201c415c808b01be066400887c90f961ef43d4801d009e030c257853d009602041a18c091d1a0cb411a8e85005e449422284250399004608f831d009606cc704810b1cb2056c05d83ab0272022c06f8043033200440c1813303ce061c5f590e51e2e1c8c28487a7061e30241f7834f065a044c7424187809639640cc81b31c12056c06f813303ce042c045818300e21aac08f870d063a06cc704810b009602ec1d581391cb2037c0cc800119d607d41f78c090f7e0ca41968e85185e449426e8ebb030e49342b98ebf0cca55920c3c269068612ec7ea413380e206cc704810b011606640c1804b1cb202ec1d580df0f9e3fec3dc80c30d5607d208fc11f00e2061c355804b1cb202ec0d98e090216056c1d581390572022c06f8199026600440c1826907de07d43dc87cf03ce07643fa82c30686166450841d984d2201c2cc8fd511362c52099c04b1cb2056c04081990f921f2c3cb87bd0fa2007402881e71d1a08d488c802b1d0a04cc89285691d7d047e05d81d907a6012c08f8c0883eb013c187805107de3ddc806946e830f012c72c80bb03663824085815b075604e403882b90116037c021819917d6439478b84a90a121e9c3d28ffb0e461ef43cb87cf0306079c1a4830f00a20fbc1a78e8d0226061a0ecc0010096396405d81b31c1207d408580710572022c06f81990b8a12bc87281d90f4907d602581b31c12042c72c80bb00e20ae404581990a7a170400e87bb03b31e5c0c1836107b106ce0ea80bb809604e40bd80bb03b201c475482c11d1a0ae404091df0b8208d4a618304827304e41808e08827337240258e5902f6037c05d819919ca04e40ec83ab03661f3c3e887b90f5e013c4a8830c83673724084804b1cb2058404580df0332079c0d987a70f92030c0c1818503ea1eec3d78599250507d603882690d5605ec05d804b027207641d581091cb2058401a808b01be010c0cc801d009e0c3c1a495410f6607d47bb87f507de47e20fac53d095e088c1128fbf0efe111421283f7039b10ec75a41b3809639646e4816103321ec43de93ef0692013a038c04b1cb206644a787a70f621ef41808e0902b6013c0388dc906924fba038c04b1cb2253c3d28ff100e20fbc75081b3185e3a141808e0903321e9c3de804f067a0074391817b017607641d5810b02b61e5c04580df008623b400881830692142408941b3865a475c13f82a72452353a089c53d032a000401b826b0f220d942b488091d7e21344cd8541088e3ab2038ce8d0176278416e804b1cb2253c3d387bd03320824028c343009f056c874404b838607146cb8ea900963a3416e82c113c1012e028853d009638240dc8e350216071475481c31b2e011404081990002013c038823103f600bc0fa94c3039a07fc0fc82e3168e3a1422180371d6a14fc75f81770a4a06cc0418ebb190e044a0fdc0510a7a00040fd8219227a3afa10cc0510096382429f8eb5000202040e281c300e20ae46cb8045033208e419992c70c623b0413c8697257e3aec6a7837d006608644a641fb80e20ae4028804b1c1206e471a81c31b2e01140cc81fb1d7e14fc75a845d08c2116c75d8ec11d5a0df401c923f04334c7c3d341fb838a070c04081b91c6a365c754846908ca117c75d8ead1d6a0fe496683e080e3020411a81b9038a530c03841b3811611a42328ebb1d5a4bb41fc8fe680e30714754808104763f6c1824051837238d40e18d970116012c704810b038a3aa40cc80511d7e03343df87a900e23aec1be92ed24fa48fc0618eb51d1a0ae425787dd037238d40cc804b1c12042c0288ebf019a1efc3d481c31b2e01c475d837d038a3aa4045927d1d1a48fc15c8ec12176061e88c8e8480e306640dc8e3500a2061c75f4051809638240dc81c51d52070c6cb8081033205dc18f805102020b7a028c1990372070c18f81771c6a07140258e090102000475d81b300a2221c2a492cf1e3a132c6a781fb1d5a122c5208e2700e2) (ReplayFast.packedGroup 6 0x1ddc1b6401f836202fc10080750d36173401e89e101363df4548869b077a1c6ca2088d30fee201407187f1051623444268457119e0ab412380470a12046c1c88fe31f7e200442c835f003e224c19d854323fa4d0c2f88c268237142438d944111a2213478a8fe325b500f601e811b036222cc03a83dd1119046e01e8277036222cc1e7827f1526502c0bd811b08ea52ba0eec0bf102a3bfc8e1842a836302fc34d83bf0362205477f833883630efc05f81b103ba2a141ca83730dae1bfc53e41dd877e1c6c0ee834903c20e54144829f040907860d88075157507760d8820100ea28841df869b29a2233c3c288d311061fc434382f30e36089422b8395225a40641fa898d03ba0784129835f100221cc3078fbe85130e5417b4205877e1a6ca6888d30fe2080434382f30e36089422b8075072a1b5c1fa898d0d921b2c0ee81e104a60814474872e840b534446887fd0e360f341a38fe8836306c4386831e836301d41df869b017e0dcc7bf88d310f2245c3f888cf100e044c51b8a8311aa1f340cc875103620e445028311040a0ae41ef9314840b0e0c4f0827706fe287c0bd83ef035d06c61008075154e18e41df869b017e0dcc7bf88d310f2245c3f888cf100e044c51b868705e62a0c112845711aa1f3448983f503ba07843c1878f1ff6200c18f831d06220e74a528ad706be4d7c102817b0276293414482870362136c87c431f80ea223205fc201017e181c73842338906239a05fc0bf0402189c03a8232861b1a6c40b88150f0a3bfc3639060853f0efc486423394c210e4557418d8772287a05fc075031a278411980bf116616d454e40bf9f5a3d9405f42338d0e0bcc0fd8f870ff1063603a868705e61a6c0c688b31f5a234c43c8f7d1f6a07ec26b803d111a293454e870d15220c7c459807505e609fc3a887712956000419e939f0bd906360c6803d80ea1a6c51b803d143d0636100862700ea06341198629154d08ce03a8aae831b0f3c1f2872920b20a7c21b823300620634186888c8857513c50942018d0e0bcc302889f1dfe034e8e18075143d026e44f8eff13c2510438d83e080eb1a1c179871300ea08043a683b9077a026c4f0407581a618d403a40d388560d4c069442b84fe143c1a9839f11b22882069c42b01a60df2215c3ab14420e5446c40d384fe1d443b8836d0d0e1a6c9c283832372288204dd18d1442282c34382f30e261d341d594d5074901d603a8a31090a026c52340758d0e0bcc03a87130d36470456b93150d2205ec1d58a470e9a3dfc3138e7111a621e47da8a5b087229f40698a8a88431db4612441d81da1392209c51d223910162ee8590880734f469a81a11a8d0ff62dd88b287db22cc0f68dc487c3470c50943dd873a4eb21edc59b14f10f6631a8cbe878b1dfc91743c18232423484a914a874f07d41d2c35913e10e1e56b837d914a0d64446437788ee1c7a1b8c53d0ad6078c73e908d1bf500362e0819300190db6179811e86d7137c51342a7815a0a9a088d40f02220e921b3c16f1ed9080634d820086cb1a0c37b88af10fe22043c288a3299a0fb49e0435b8b9a50d2199c57d066616cc53b43338afa1bb45398563066629c219ec57d14e6158c1df8333a31629b20a1c15b17da050a196c17105d50c7e1ce935e863309c49e185331826473a18bc71d0fd90c3e1788000830723ac0c1426f91d609ba186c8eb0a210c164758534816323ac058430391d636c2180c8eb09e50bae475895e85bf23ac967412191d6048216ec8eb13110b0e475897c854f23ac4bd42a191d625da14cc8eb17a10a5e4758404852723ac4b7427d91d60c0a018c8eb0061020e475808284db3074510426baaca0daa134ccd11cd106060c094bc844b1a6c30c409b8d22026a10cc3431d21082615e800084031b4444f851883f71a74a3241f586a622120f9c2eb13b1076631e8b0c839b1db4a0741b38b36243a0d5c3891415061e1a98b5882fb11dc0be41838e1a25fc326417d8d2a195209cc60d10fa24f2099cc1f0d41049650a85a314190446a2983a68197168c525409f88ea025a04dc69b0d0e0bcc13386d1070e0a5c44f846e812f0e240bf8367076222fc39894cd101a1b241504091849e094c35f407594320d244ff40699cd2148c71e403f8122027a006c06900ea1d14385800d210600fc01181ed212a0f6c3f140758e1600fca26400d80d200347af40698e1600fca1f406781e607aa01fc70b0e4e00fc82b80692106425403340698e1616f401f874b0bde1bac39380230a1615242bf858126721c2c785866320ae1ce40348ddd101e14e2034c4f71ebe285c0658a5f1db900fe3858727007e1d8c7ba806900e719dc7af4069a10627ac033403f8e161c9c03987610e8a16f4011870b0dd6142c39c940f007e0ca47af86770b1500fe03480750cee00fa03acb670e4e142c8418bdd022255ac09783fd040210f49ef886280d32d9c1d18af50e4e142c09284810cee0a643fd9083022201d2011c70b00461c9c375806906da025c039c0730e8d025e011870b00d207b4375836d06e20c6428587270dc606ac2de87390e8a1d8432a940f012e026c092ca8f0b36292a04dc4f70cee297c84186a50c8e04ba04bc96d12320d6447240698e9e1d8c3a540238b9612bc285870b0a7a1ce456b80230c9a1994394855d2626503c0f680690702))))) (q (q (q (ReplayFast.packedGroup 6 0x316c01a8121193633d401b8cf90baa1154076815d02aa06646de815d18224c7c3c88cfb0496091465882cf198505160a28c230242326c04687e907d233b20a2c121193633d401b81451882074c0aa8fab004a322c3f4819e828b326c8ef8c5b006a33e42ea80ed02ba010c0438151028a05540cc8707095e12c47a78cf2828b326c0a281151916067445941518bee17d40a88153020a0664040c77b010100de0908c9b19ea05742fb85f502e2119401b8cfb04be089c14c8c4101f6010c6118033010e15340a891df020a316c1e285170b1900de0b880ed02ba17dc2fa825308ae00dc658825b01062da407d8c411846010c0199165010e08943ac877a806f094c01b82251c02477c6458c5b04670da414441218be617c41458cf908ca0484149823319f613fc12d8cc319620a3484691df037a06ec62d8ced18820c8c1609120851b00dc2f985f102c608941a68830851703fc0b78cf502ba17dc2f984550516360c0418cc3047e097c12d804719f632c41438037111221ac40f80650f2a2374071822b1846310415c808d03760342145c45502de17d42f9846708b633ec679828711121d6c960842e833f33b40cf88b2851317dc2f8832304210a1e2f985f10e5a094c22c864284cb17d42f8851f082108ce12b8292844b1544679804902ba058c22692de840303b40758cf519aa095c17541638bea17cc29e855119e61134217415d82ba059c64d415d82d6058c0ae8cf918b6266463a41ab805a494a0a5c14b0d3a1bdc98e8584829700f40a5937d0d3a1a0c39f81ab0c4e18bc31a8aa3148e1c943568695040a1d545ca88c7107a0802102c73b0e1a41ac18b93c283571a7437b86830d7a228444f8785106e53341c183530712307c0d5906b283a0f4c4f084b51165052e34e86830296081435e88a10f0a0d4c89689f0840b18d4313869d1ce2080441c8785225a27fa100c4752836108c259414b94120e4c602811ba8e62af2069c5bb281d00f6069803d0465034e01e8c0f090602fe1a9812481431d4420a403d81a6046c01e80a10296503c2d2949d0e16028406980bf023600f40a5940f04024f6c451886f104e1a7443b84090e7211c4342946b040a1c9c375850b209e2404a2e87ab0d9a1c5c60f89c504ce2252102c11b007a0284069814b281e08042b783da8403052c54581db8b36503a0a5c76d24da08949eb876d24da527a050c03d0236052c3b68a9124da167c539403d8236034c05f81db157a00f4539946b040100f655385f1157a1ccc238869d0d0a102c01e84930142005c00f89db11a61a4c43c88910d820984a0a4201802e276a01ec03d1069076e08d80d3017e0994102869d03b61c2c00f88d326f608920edc20103b6535c00b83b3140227520edc70d03b50816210926d04090996069811b281e51b42d2869d14ee29b44ce86a68237046c385826514e6167c548426582361c2c06982250e164f5ca4e422594da167c545420595564f5c53b41db8766280446b41cb802e273208dc0d3017e120c0f084f7281e081408d81db171e120c1ac81ca83b75154a07411b8d3a046c33b940f044a503ca4a889f106e2284179827f0cee11c434e86850eba12cc21181db0636191ca07859b0b4a29a41328a790b8200340118f0d05550996241856b06b2348468e81cb112e0e741338c1883b71a74a4a889f106e11c4259842311521e1c179827f03b607b44a281bf0bae1704a4c86db07b50896179827f0e8e07f475d86630cd6077208dc2250eee1d1c3498aab13be21dc1798409023508963a88017003e1ddc469937b044908160f0814b8296503a0f0c0d30d3a078410284210e8e1a4c55389db0be2099451b839d111909961e1880b0935081600b89db171e22320f0c0d3017e08140f0835304ca2e3c1d24265802e17fa112c7470d2627520f0c4710d3a1a1421087470d26161439b835304ce0782102cc19073a0e9a100c017003e234c43c86f9146213bc4ea41e1912a28620eed39f05fe526412b92228237120c61b93b71d75044e4e880171529034e4308a608137026c89640bf89b6298426d8860813722fc01eceff003f007c34d938b1165007e8e1869b1f1a284c8e185fb0ea616fc5074017802e233c0694017840206c400b801f0e3600f405f842b002e1e1483086c9072a1fbc4c69019225a08040d8801f0e3600f403a868705e61a6c46988d110f221347be88e91fc6094c22b835f0ffe200440187db1f7e2374387828704ca084201ec39505e61a6c1dc919323760c3446988d10d96094c1a883f50fe221e43fe8347131a10747be401f802e0e540d880bf04020bcc34d88fd11f6007c7be8a1307720c341298351083a0fd200fc0bf113e3bfc1f04017817e005c03a8a82802f077400f944f11a6233c3f88879100e005c01e891d022628e201ed40f0d0e0bcc38d822509c6513c46987f110f2233c403803d09be026c26b811b0d221ce423b868707062c94050828d292209844f086b70ca9046ea07868705e61c6c11284e3289e234c3f88879119e201c01e86910ea252e201eca2511e2044a00bc01f04fe1d4401e81b1003e503c34382f30e36089427184df116609fc3a8811b019e1f047bd82570c8e52047ae80170eea174c4474017802e0f7443a411b803e503c34382f30e36089426f8a5f14c61a448e0803a813723d40898a26807b) (ReplayFast.packedGroup 6 0x19411f800b19f2011c62d81750f8e0bac67a809318822da42368cfb2a8e09346618cb1059a4462049c00b19f2011c62d817510421e7440e875b007201dc679812101f6308c04392b680ef17d42f984b10859011e40987b7006e31d40ae8910802300dc63a804502ba066c0d081a31916310467681e919aa03ac032824304a209246618cfb002232c2005c0431936204c3db803718ea002c62d81070a3e4dc2005c5f3006e31d440e875b01aa33cc01c88130086326c0238c8b0f723fec412881f0fc201140ae809300ee0a1c67d805d00ca092c122824f1962330c66a81f90c2e08dc16582b9059a33b462081a308f6002c06040d58a7e0e8202ec5f70be2017407580e519aa308c984893104fe083c65840938072207440980431936011c645840901aa0454611808f0ac61bc487a827d18e2024c13d8378822b00e440e88130086326c02380d5191620843ce87c70fa2057407285630812174494a90f503ce02140cc82ec81ab444464540478f7200dc63a804502ba17dc2fa801d0336042c29e853f0ef633cc042808b0112310461184d101e243c406a81d719da0d1466182cd1ea2335467d80eb04a20192021c8250fd600e401380470a2e010c67c851f18b605cc88881151915010e41287eb004e204c01c803718ea01140ae812701b603fc021413d849e3352093c81d0072029cac041219026209401b8c75008a05742f985f108be221c11f806501c603bc6208cd5044e360c12d8cfb19860d346584027806e31d42f98451089e114c2238cf919ea33ec67981770202009c9508cc3048232c2023c8130f6e00dc63a8047223a316a08ac81d0f7200dc63a804502ba30442fb85f502161dec04580891882308c33e8199038204f41a08cec808f00e4409881d014e011c068c5e319fd029e01b8c75008a17dc2fa81b90386322c620810b01a1011e01b8c75008a05740f5867101b6010e66a824f00c900de021816f006e33c42f981bf0e124254863891f19e6316c29e8cf90896192c5ce8264808700dc67880390bee17d464d80470332029c62d81d303aa07246208ced1916010c06f808b021251fc3be87a5075e48fa053c0470332326c01b8cf10bea17cc2f891df0a7a15340e981d50392156c67c8c4119da322c679845101be022c325882b10361f1c3d38411247e20ec93e85170572335466188c91e3d020628d8410808f326c0238081212a316c01b8cf102ba114428f82650f8e204c42a87b70aea4a0c29e8fab1915020684a8c5b006e33c42f9808119f2114428f8265103a204c3ad87b725064dc464581051f5631dc29e864b19e5020684a8c5b010233d42e6803719e205742f8817108d21e6c8468551020a33cc96b80b681031754023c91f19f100de08a9095010233d401b8cd50be617c40539079008e21cc3ef812119f6094422b86bb0c810486012802b005a316c181824f0512480c6584047822a029c83c8025005600b40238c8b212a316c3d9812119f60c0c901910f196104863d98115014e431c0238c8b212a316c01a803719aa020467a80ef04a2089486d8cf8814f00dc0a28cd4808f045484a8c5b006a00dc66a808119ea03bc0ae8005226e3eac64d8cf90a7a17541278455024e216c42c87e1103e22ec7df8289050e33cc0238cb119f6029c6614115806e33540df8114810300dc66a8463010233e40a88c9b1306001411f8c8b02aa06640de81bb19da310415f80e1011603043d3881b032a1f9c0908cc304aa09646588cfb0512058c8ef8c5a82ab179c2319089130505460408cf9123e020467c846302a2173463580810a9a33e20a8c08119f205446298c5a82a300dc66a80eb010233e40a88517250105460ae819903ce1f443d79283252e322a0a4c5f50be6112c10e41159936075408a414787f613048b192c70c2e07fc25c8654824317dc2f98120810300dc66a8081028b0fcc64d412184560aec15e8ced03a2310208ac3eb19d90346045877a8103118c01b8cd502de260c0028101010241e484a8c5b004a17cc2f8811519f609740138cb119860c8c89082b9057a0344620411598b6322c143888b0f5e436a040c005191608fc0b7803719aa17dc2f981bd037633b462080e1057e0d8c3d387e7105a08ac66184d3050e33ea01bc5f70be600dc23181030102326c0b789830586360c11f825b19f6330c658811519f20a1c444888b0f2a1f6c1168289067e316c62a8cec822b045494f4081806e02048ef8c5b024233e41968e01047e096c64582331961048601b85d1281e177c67f4081806e118c08a8cf90ba2020208ac10302e20cb41618d83047e096c67d8cc3051a32c2040c03708c6020462d853d022a049c22c8cfb058605240a38120824f057447f4121889631dc67941158ac600dc23180810a7a304442d8853103e1d6c1438cfb058604542258cf307f613049b792890929045601b85f50be6045421780e519e6308c1fd8c96810314f4081815d02da0b0c0418d8319f608fc12d8cc319620a3467c80618e5a11642d38286806f048401b80810a7a326c67a8cf90baa11540768115212a06643828060822b33e40ae8c5b000f00d428e88ff24ae215442c80070f5e3efc1ab81268103048464d8cf5006e33e42ea80ed02ba17dc2fa91df18b600d40a28c410086054408281151916022c0ce808082a30514620804323be)) (q (ReplayFast.packedGroup 6 0x29c022805f1846021c3be882b01ba018467980110be6009c21880470a7a4a7c64d40618022002c1148cf080bf002c678801108c6127403b8c7a8087002c67880430a5605d40498010808733e4021805f1845010e06080810022002c678803718ea1274328852905c233cc64d8c8b089601c4021405f8182017c65880d1001633c401b8c75182217dc2f9811500c233ec93f802f07fe0fec04a83c719e6193422580430c2a20c466187eb20250186060808102ba01842e891711935045606080a7001633c401b8c75008a17dc2fa802d020a043c93f8c8b19f602243c0828681a3002c6788c1104a6093c1228cfb19aa330c93f802d059d017e12580c1014e002c678801108c600dc63a804502ba17dc2fa80d10b9a174464d936d1916042c044805f0ef615b43da816518810346040815d01a2018467d40d18182029c008800b19e200dc63a80450bee17d42f980d1193604040b9936d09a6322c661810b01124fb412040d18102029c008800b19e200dc63a804502ba304402380e50292050c6798343028e330a060c0810022002c678803718ea057428b80d11846045464d80470ba203940608b9903ce33cc22c81df07f633ec241936e822b145c0688c2300be322c345801080bf0204053800b19e20044231803718ea01142fb85f50216017c0448c9b0efa1eec06681a7188203de2f0816481a3002c6788bc10021020629e808080bf1744957805f24790306225843300850206008800b19e200dc0408c74814f00440058cf100662f0461140818a7e1844679405d8e521632008c05d193633d42e9801119f2503c03bc5db19fd01760058cf1002233e42328cf5006e31d4022815d0bee17d40bb80771916042c0538c23006603a4044877d0ef61eb43cc8081188203cc041823f00ba1e3462d84492566442c62f8cf2810300dc63a810b034e020202ec5f50bee00dc63a80771916042c0538c2300660114044877d0fca33d4074800b19e2004467c846502ba01e411f878d00ba115c67d40a7802233e40058cf108ca0b7c0538c5b0a560a0a053c01119f200dc63a80771916042c022815d0bee17d401a80d10a2e048c1e287ad011631042ee80a7255901de0608077184503060088cf9001633c40688517006e31d40608c5b020e05dc2328cf5008a05742fb85f301d2081c0918c410f5a03cc4a3879501060ae411f822b22be330c22b84d319f501de0088cf9001633c40608c5b006a119467a803718ea01140ae8c1105be1cd411f8c4101c64b54679844925be01da06ac5dd0b1103460058cf1002233e40bb846508090306295936c802333d42e7801119360344a07408181c6002c678803718ea01140ae85f70bea1df401387bb095e12c409f8cf30a7a3d3a013c5f70bea536a008ccf508aa03b42ea802718b600d40408c230022147401b92a518e9004601b8c75033206840088c41106643c402184d119e5020601b8c75006a0574060885d01aa0684620808111fd035601b8c75020e00d4022815d0bee17d40f387cf0f721dec44c808701023102060c15d0fae00440f34027806e31d4013819b0342322c26c8c408103002c678803718ea14f429f924519e5009e67a80270baa03b422a800b19e200dc63a80810a2e2e6429e853f19e649147a78c41095e16e40608ffb0f9e2452060c03718ea49dc9558c8b1826308a040c0270baa03b422a800b19e200dc63a815d03ce1f3c3ad804319e64af42419003095e3d3c028c5b51165010e2fa85f30a7e10ba013c5d5281d002e2fa85f10016009c67c84510101009e00585f50be2014467a84690182326c0bb85e7004e4b5c208402780a233d423480c1193605dc0808083047e010c62d8453088e009c67d8cf30fca4a843ed8289196103060288cf50182011e01b804718e903060218c5b001600dc63a85f50be2148420888e117ae31b42298cf3068614f467d8f51198501462fa85f10016010c62d85211ac1010e0218cfb04a6014464d85f10bea002c22984110a2e103c2418175007200dc63a80450bee385409890d1191604140608cf5091622dc611877d2546022c62040c188d216442f2943705a901462f885f50016010c67d84530822145c20784830a52123c611404382ea010c0288cf50be217d400584110a2e024e48d8cfe80a3014467985f10bea002c02184110a2e103c2418175006e31d42458c230a52444464d8c8b2546066c6208c59258901462f885f50016010c208851702ea30442a782ee808711b40ba85f70be2018c227844719ea33cc1618cd50086326c01381010fca020c95087db19620844107831d04fe0a0419b8c22808f066c0d08c8b26963102021c17505860fcc66a400b807200dc63a8825103a204c3f58ffb0f6e010c64d800b088a018c228844f08a6111c67c8cf519f633cc0238cd500a2316c02e80f701fa310461181a1129a4aac15c82bd095e1f7466140518f7200dc63a80450bee17d408380510ef606640d08085113a310202ec03718ea17dc2f9817516aa404c6614051806e31d45ec83490011011e005845319f6113c67a845119f2204c3db803718ea057416181751222316a005c043193620743dc88250fc2204c01c803718ea002c67c8011008e316c0ba809301b6080402e8cc300a2322a049c039102600dc63a804502ba019409e803718ea01140ae88130072) (ReplayFast.packedGroup 6 0x61429e8ecd0b3a12fc438801b156d021e9a58d9925f21e74410802718063b32009d40f001700ac28b80051c1639840ad80450b9a01240098d55001614ac2ec8ecb186e3b442278dd124f21f4442181e709ce13ac0cd80b5095e0bd40608e368017398402485cd000a382c0ad8ed50bda135c005934b1c6e066c95781890a7a14fc2478ecd00fb1844765400b800a382c730815b1a02002c6cc80b51322021c0f387cf0fa23fec7f880c325f2028c23886ab0922098c330883f0966112c29f8b988027398402485cd0056145c0028e0b02b601140098ed10bda05d429585830afa3b2c227848900fa38dc0cd900300ee12bc1fb83f9117901f60098ed1005617b42958ecb091215f42c181751cc201242e68517000a382c0ad804500ee0fdc1fc8ecd087616e46094077889e103463287c7047e210c04184eb01f60bd400040139cc201242e6802b0a2e0014705815b1a06176476a8077255e38dc36f808f05c202d496e84831d964b2422880131f4901de2ec8ed51cc201240158517000a382c0ad80450a7a14fc7668611097e1174765843b0072114401783f71fc21c3403b8e3705c23d04241807d18ca193c10d866c80ef398402485cd0056145c0028e0b02b601140cd891525b6496c3e9885706aa15ea015c0051c1639840ad804500563b5403b8e370336029c2e68049255e496c0f3853d0a7e1f4c3ea8ecd10ae17b43088ecb0dde0d5492040a780563984049c0931da901de0158ed51cc201dc049c5d1281d01de002802b0bda4d2c02ec0b51166073c274402b82ea3984053802b1d96385471b8465009217340028e0b25a24aba015cd030126029c2ec8ed10912113c01c84091cc201242e68175000a382c0ad80451a0604c470a82ef005a00ac71b92c500ba066c76b86c51d9a400c1288247096201da060c1291d41029e2c380959a06024e2a582ee80bb117c02e949a810300147058f51043101de6cc8ea114063a42024c0ed00923b42038ce61090612741958d5480b3039403b8d54809303ac07280df00923a846aa8d9909da0202024cd0301d6039406f8ea11aaa366495191eb092e127c16440438e1a413a003c2431d21001600381bf123e001c0df8005008635540748ed10bc20d9a021c005000e05bc0df8d0300b21b742f08d9901c63b42002ced5000e06fc0388d55212a373428e80051c6e3734084816b00863b34024844b22be093c1258ea1043e3a1a021c0051c6e042400380f902d605bc970804300aa457c11f825312ce3b5a038ced502d6001471b800702de06fc0498ecd0ab6010c9808995005a04146e691091da2025401b848b1d9601c4023915e812b00cc76a816b0a2e50f40389245008e4af46cc878d09064cea049c0051c6e00cc76a816b000e06fc024844b01263efc3d9909521b63732049c0051c6e0224003816f037e093c1299095008e3a8476b805705863b42002c005000d0166a078f6d0989015e765943d18b9001e04988b31cc2078c04a8ecd000e3984053816701823b5402180d109a2074c92284cd21e24e04765943d1da2355402c805711f1034604a8ecd01823b540218e61000e029c02a91df00b103067308167012a3b3400380a7252e38dc06081e70f9e3fec0688d9921ca12bc2af40d188be074c929802d0f35030694b8e3708be001c7308199033a1e6c0d58d98812b030445880c1252e38dc04a8dcd021239840b08171014e47840f39247202e1f3c3e985171ff62f549408ed71da211b412e92ed01060fcc6cc80f51d41030600391df1daa112c7308049014e0162023c24b008d016676a8dcd0a3a398401a83f31d4205a40608fbf1fd21ecc02c40c1848a092c7488e8703f23d6c2744047808e3a1a003c0950a9a3b542ad8ecd1cc2029c2e88dcd1daa112c73081690a7a001a053c0ed01ca037c7688d5525ca366204ac16d021a0534049c1d509d1010e22a804322123b42046c15f0a7e3b2c76b844d006601140468ea1012a23844bc881d10261d6c1d087a30c0e182431984af1d22024c0324095808a3b5c765853f02be158c22680950eb6214c59f8576812b0234750844d00660e843d186070c1218ac31684af1d2242bc049d24301ba3662046c44d0066039c128878d0f0642bc3e3875b11c218ac1d04081a17a09fc04680f11a06314414a82a51d0e12f48f584fb05720b3476b898b071a3a447658ecd03ee4d3c881916c80ef340c07680eb01be3b447508d99254649ac34a8497052a12f416491ea808f340c122824f04a63a447508ed7059e00b40234071809201549228ecc80c303a406e8ed100bf05946cc4047a8c249fc1678315025652f2021c44b08a23b341fd8eca806f1e2c885402787f2111c20640118bd6080a005c0110016017c0238c9b00c207b2005c00b19f2020401b8c750086316c08380270022011c2f08c9a80c3002c67c8081006e31d40218c5b020e066406687bb0f5e104a02fc03718ea010c62d8107001633e40408027819a1eec01b8c750086316c3d7800b082633e2005c00b19e2004423180271882017c03b890480bf004401384c71881009e2fa85f7006e31d40218c5b020e029c022805f1846021c3be87bb0f4a1dec0308cf302ba009c038889917b2253421282b90f6a088c6619119049632c2038c0110bb2066402391911935009e2fa85f7006e31d40218c5b020e))) (q (q (ReplayFast.packedGroup 6 0x1e542859d14f1000e001800711e63b42003c007001638dc00780db000603fc00080f31b3203e46aa803300263b5422a801d095e01ec2588ecd087600bc0028e0b034e01e4010923f0e320ae411a8e908043000c00780f91aaa001c0058e3701b603fc00080f31b3200cc0098ed508aa007425784b11d9a3d3c76584d50f4a3fc495b401d800a382c0d3810b24ee1e9c3de935324c209441218ecd1dae3d447484013801638dc001800f01e603e426a8d551b3201ec26b8007000a382c2ee80d51336145c7658c3722c212bc25881e51d9a0fdc954400f8026000c2ee801d1b32002c71b80051c16003c94e91351aa9003e00180130bba00746cc8007095e12c42e385c51d9a0714007401d8026000c0b981c32029004e76a8455000a382c0af800b1c6e135c0018173008a13140098d550066123407492b30f3a1e8442b8791109208fc2758083003a145c2ba857b0a7e18fc76684611dad007676a84551aaa03a424684d7098a002c71b92b30f42212427384af000a382c3ce87bd0216001c00e819924c23b347a78ecb094a146c51f401d9c6e000c0028e0b22e222cc01281a716563662009c4d7098a002c71b8003000a382c681940f003a04dca1b8013000645c40168ed5000e16e40e183f11b3212c47668f4f26ea3b2c59f851b14e5007626b84c50006503c0058173003a1b84386852f025e009431b867b06fe00840e285bb1d8e016c1d98b1880434c64001401d8a2e135c26280070006503c76a8455001638dc0b980051c16340c00e812f101e00b401280bb0166105c24180210cfa36640d3804d0b52332c7664021800a382c0cc85b9041a10ec986401d89ae13140038003281e00147058ed5001638dc18e801d033207142dc80c71d8e14fc7668fe126ea3b5c59f825318c1007671b80051c16340c009c67d1b32069c459400b8016000c0dc93188017000c0dc936d290a1c34003807b01b603fc07980f9000236646aa8033091a002c2ee81ec8017145c26b80051c16011476a84c502be11540268ecd1fc210fc21d84af010e4eaa003c003000e002c009948500864db2009ce37000e3b2c0058ed508a20014705815f0a7a000c00e85cd0a3615d401088551aaa3fc4009401d9c6e009c0028e0b0216001c765800b1daa114429e8003003a3e94aab84c4804f002c76a80070a363b2a005c0950a5a1d2c2be80070006002caab8ed0801715f452784d7226a1292003c003000e177400180070a5611940b98590800f00147058ed502be14f40018045001635540198007004e17342f08038804f001c0058d551daa14f40018027281e1314015868b1c6d00ae00180051c1605cc0858089019a1efc3d48f6d000605cc0e181c51b323b1c06e894d24fa0afc7488ea101fe095c6988c9508c63b3493d8ed0804f3b540028e0b0332009c0258e37034e00ac6cc404b80660014705815f0006011434580399da203a40238666804f000c00e8e370d161312003c00b1aaa00cc0028e0b1daa057c29e800302e6011428b936d1c6e042c00385cd0ada009c08084630106018411f87830f7203340d3805e804f17340028e0b00064db471b810b00663b540af853d008a3b44074801d019a1efc0238fbe803b000c0028e0b0332069c0f580f31b31001e001851726da38dc0058d55006600147058ed502be011400e8199034e06a46cc8ec7004e00ac2f085b100263b448628c730f3a03a416c8001000e1e42015c0670005009e222845501ee3b4200ec0051c16000c28b936d1c6e042c0058d551daa14f406687bb1fe2503c009c0890bc23b4424680e90149002e76a80030016004c00e80210a2e04dca1b805128750086009853d00060014705820d1f4a38dc08281b92181007600181730b9a13147b685bf176d004e0028e0b1a06066433e8d9918261002005c00308aa3b442f0911480073984015851700b2028c001853d00163b440098ecb0a563b5481984551731004e0058ed10006398402c801d0056145c0028e0b02b601140108ed502ea15242bf8ecd0ba612241fc80768017000c29e8e6100b200740158517000a382c0ad804501fa002c76580390042004c76a81750a9215fc0418ecd047e24dc3c184830f720b842b0400b8006028c00e800b005639842958bb71daa16fc025401388a2111c76a85491d99000e0158e6100063b540ba852b1d96004c2e98ed1004e114c2238ed712723b32013c0031daa05d400e8e610056004c2e98ed101fa11a4041823f0a563b2c01c80590a2e0014705815b008a1e4403287a71026024c2418027081a3b341fb928e8127000c76a8e610026174c768846900b2007400580051c164a8c1708d9d1b3206d471b40038146398402c801d001600ac28b856300423b2c05885d1012626d400185c308aa2edc76840a3803a39840028e0b1a06066c05a86df1c6d000e0028e0b136a000c2e1853f1e9e3b32049c021008e3b2a010ce6100b2024c7508021003a092c1228e871d220a7446540939cc203ac1278021803a00ac28b8e610ba200147058e6102b6011492087d5007200840f38ecd033220a405a408784a2090c76b86171d210076730800b012600ac936800b0a2e398400281750a563b2c00985d31da211a400e81650169007673085d31da2355424780051c16021c71b810b01121dbc3ce87990f7a20843e2801d004e) (ReplayFast.packedGroup 6 0x1c7c29889e1081200b2021c03913be010c2db89ca8087010c01c89df095e01140248725008d012616b83ca808f00e44ef804513aa29fc4ee89db0c6a22cc01b8475095e00e44ef873f0296025c1ac84d7138e229437182a1008e1d8ca058f5718e20e0c28984a4808f3e7c01540458b9a034a021c0390b66277a01cc9d900722774193869b13aa276ca2887210c6a436405e91b90812158c45283830de2250a01cc9d900720cbc4ea870b0e7e1a6c46f84830a2e276ca2887210c6a4364469840902d621e482786bd0d7e02441c580ef248216ba01cc9d50ac643644ed4037951e2a4401f8a950e7600dc54986911eea073401c8a790e2a15ac545856f0cb6295c20484770d663f0c1c284aa80731a448ce90570cee1baca708329074d00de01f8a950e762a4454789d10dee00dc53c850b0e4e00e446388bf10f63c6c0218045114a155c54540458a161b8c3508a2d0612285c8d04043871e0e5c51686e3114900e678888ef114a0e3c0994037951e2a444e8803700720bcc1ec8a8a806f2a3c548803f152a274434e8a570b6e503c01b84fd116900fe547801713a100e61c1839520ae2a4a01bc4a7151500d64e584df029500ce386860b0d2a1c34831803304e609bc095830480671a5483182af0566085405680af04fa0b72017c59d281d00b61789444804b18949ba861e8027197434c94370e1a004c5c78f5f03c216e41ce80251166064c1f385551166044c461817f0362271a012c5b7002719745c78013004e3d7ca07859b0225004e0098b8f00560f540f6940f286e0e7432e80250b7a13dc03981fc804b22cc0f6940f004a00bc0fe82e5017200b2017c6b9103100b60f6940f0cee0ad452592090e9100ae17f801d0001009e5268a4b139201d4528401d93c24ee40f94013a86e2e3c32e839d0e1a1d1c00e940f004e004c0154027805a07b2009cf5f281e004c2df802680573d7ca07802b0026009c34f81fd1fa6000457c93b8804f503c27b803d16f209a200ed437073a009c0c9801c805b2e3c4a294990cba009c7af80010366044a015c945293245247af800121a60bcc1c540278e1a1d1c3358663286e0e7432e8b8f1fb6170ca0785c109ee191403981fd03ba25140e18231047627843c484871831007638687470cc619740f6801d0ed61c9c459940f135600960a9908d0da500760f69437073a503c009c8b303c60f9c734400d8b660032007c6c303b1002e38e803e80131abc344400582ea159a001c003000a016473040058006036c68180051b32038c06e80e11da2355475085e10012451c10b4009870a1d0c14a8672800b340c00281c30cf900160018d5501d2241c76840038012003c262800f00123b54151800f0b9a000c34b8ecc80070074009800f0b9a002476a80051c16000c6e6810702b20114225853f0016457c0128101008e3b2c0048ed5000a382c29f844b00063734083815917a645cc05b84830c7613e476b4025800637340028e0b016a31b200ec0091daa000c6e6851d000a002476a8e0b097e3b3429f84af0006373400e810702b201148af80471d96053c3d1401d80123b5422584bf1d99004e00785cd00123b54009844508aa05947684013801e1734004801d1d9a0094768903303863f3400280031a0638dc01684af10d235540138013001e002476a80031b9a00147058047020e056401a80450112457c01583f700d900b60048ed5000a382c0018dcd165643c401480851aaa015c01380470057041c0ac8035008a4d4c20c402781e6003c2e68fae804b002476a80051c16173400184c7004a070c87881651aaa118c235943d0119009600482a8803b003c2e684c3001e002426240138012001470580031b9a0564765943d091600da007c0091daa000c6e6800f0a3a002476a80051c16000c6e6810702b2340c92b812308aa114422c844b0f5a3b447658ed71d9a1ee40a081470431003e0048ed5000a382c0018dcd020e0564022853d0a7e3b3400581230f66003c93a924100fa3b42007c0051c16000c6e6810702b2002c09187b710ba002476a853f1d9a018c2bd8b3f048a0a3c748400b80123b54001851d1b9900260028e0b000637340ac800b0b9a003c7308049002600740f387cf0fa21ee43d78bd90696002200ec00b003a00942ec8ed0804b004c005800f1cc201242e680051c16000c6e681590892115c7668ed703ce1f3c3dc889917b214f4040401d8026002c0078e61009217340028e0b000637340ac8035008a4b6a009c00f1cc2001470580b50336068c71b8ec703d20fcc000400f8bba002e007801d00163b440028e0b000637340ac801302ee300c7668c631b3212c40f681b91c6e0d3c78b402183c6503a007c01d001e002c76880051c16000c6e6810702b201148af84450892113c7668ecb0a92491489e80b51cc2174c923401d80163b440768e6100163b4406d80e3283e070c6cc400f8006373400e8465001d007628b82b70027002c76883251cc1002e234800b1c6e001470580031b9a004c730819b281e22cc02c83e9009e3b1c0eb8d990116007429085990b4a3b2c25492b300e212bc6ce8d54803b002c71b80131cc2000c0028e0b033622cc1f48ec703ae36640458dcd02b230e41a48353262e3f042644013815605dc23480051c16000c6e6819918dd003e2908eca80174d2c002957500b9)) (q (ReplayFast.packedGroup 6 0x1e6013800b00be278400e83af1d6228cc2148a2680871ad40214073803628d41d68a1c80df0d6489488a480db3af41f58e7a8093012400540278016009c024404b8442213c3ec404987560124025803f06b25354452403f831a2af2013c53d00be015c32380270b1e3d7417f800b0756503c1be9417004215ac01f85c31166064c0a98478807f015c02f86471eba503c69b83e906a639d450e84df141d009e02f93508043306c51b401393c20ebc1da80119416287c28383a68017002c008805f00dd0046005805f13a2004c02b940f0a7a2a3c00d82f3007e2a442b580211d49002e013806d0a7a004c03f80731ebe015ca07805f003601e4088838b05e6002c2e885cf1c9e3a8c0f691470b860042005c70b0c16415c348805f00ae1ce417f86470d6a3d740f793991a6e131c3ae822f06ee002c13e8183074501e602b940f00be008475282f300f5008602b940f00be191c7ae8e650042170c69b807880e7009c036807f0026015ca07853d00be27245258a4d05e6006c2b58ea50c8e3f4c7ae807880db01cc013c057281e017c01f807d0aca009c7ba806d14ed009e01f805f004e01fe02b81da80fb004c01f805f00ae00ac29e940f0b8a17240678d9b033201fc03e89df05e6000404080651fa6138c76f40818d6e12bc02f873909061a4487e800b297d01f603f8013007e017c02b802b0a7a503c2e285c9019e366c0cc86b7095e1ce434d801711b60a6c2cd84231aae01f4032407f802600fc02f8057005614f4a0785c50b92033c6cd81990d6e12bc284873915721c6c36a88510b36150487e8a4b0846355c03ec385064100fe009853d007e01f401f8057281e14f40888f75032d01f6770801b156900fe0098057281e14f402f856b1dc2452434f401380ae503c01f859b00be004c03dc5990059004e02b80130ea2503c01f859b002e292c34894b907061c6c3ab88cf100e01f403f865f002e01ec51a407d80261d4402b940f007e1b54433859b002e292c34894b907061c6c3ab88cf100e47140bd8387146a099c03dcfd5143900b601689c8807f004c02f803e802701a40098c250ec6020402b940f00be00ac1ea81ed116605fc505813b06e228da009c07d010201ec1ea808113c20f5c2e1808306b222943b180128107287c51b861314c1020602b805f07a60f440f6802105fe0074799407d80ae503c2cc859b14a229dc82b807d147601fe1b7838680fb015ca07859b14a2166453b90570706017c4ef850920ea099c4058f1b0a7621e440a865715724f442e98f7c80f7015c0108763215901ae02b806b281d01e602b920b03dd01de1e9907080eb1664a07407380ae1dda038ca71007a28fa02bc05706f901be01f8a9480db072c5384069942a0d4c548405780ae004a033c2ff061d019652880171391015e02b842080c300f4526405f971e0df202bc37d00a72e3c2ff80171ebd008601088b280a31dc400c877880531ad484d8284801f003c00040199ebe00641a9876d1442006402985bb0b660e243418b95117e22cc2db83b1071200a45a68909169d00a604f8a14803316ec3b6805315760e2400c86f5299a22fc78d8a910712287c1d6908f02fe22ca00cc01900a2014c39d85b307822a4450f8a83075a22cc0bf802880a700640298a36805304ec01440538032014a028c751277e006451480a100a21d449df876d0e76015c50e8ac316b61a0c37b83890e820b1445f8afd1e361ad453483890762027c0bf8fcf169641d42d1826115d205f451f405786a60282028c0a10b8201443b685c30ea24efc0c3841f06a62d2c5ab836516a501463a8876d00324efc356872500a20f5402f841f00ae28a202fcab516fa0d7430e8b0a80af0d4c5ac861d15f900ee1898213294900a60c987631bc100961c483b112121424a1988bf0ca500662dd876d0ec6178c03480190ec216cc3ae85b7116600949e1837c804b15c40f885ab01b20bfc5588311005200947af803b03ea019c17883bb1ed1006603485e30e76177c3ae85b306fa1c34371811d0a2a3c8400c93f700da2b3a00cc5e300d21db43b185db0bbe16dc2d9837d00de1d7437185030e761c3408e831120d61d840bd93731f2e064488285151e42023c38e812d0cfe22cc03082e700ca017c1748257066a0c1c11c86a300f6129400c805720b211d4313859710ca21e49ea93f080df1d7439d870d023a1b8c2d985df0a2a3c84459806d8e761c3408e8191011e0c443b1906b0eda0184473805f094a1ba419a406980d216cc7d540698ec61db43ae85b30d1e045c371837a80cf28745828b0316020d9457f40658d6a3de2031d51305cd018617f801d00dd017e3b1906b04ee1ad49d1405d8ce60b8202bc05714c6168c51e405b9c2a52f202cc07f10d900b601689cc80af290c01e8a8e80a3082c7ed404f84aa5292026c3b3138d012e45683b9073d01264f085fd076a288a023c40713c101160d28068808709e43b982db05c500e63318134806b39c45528ab4805f0fbc001402d93b2010ca07802d13961a7426f89d5005e102443b89da805f272ca078039006e00bc4ee803513b500bea07803913be1c2c82b867713b6413c2b789ce805b010c01b89d5005a00bc4ee402d8072277c2e188b30d6611dc021940f0e7600dc38586911eea415c32a867713b600b44e3819302fe1d8c485402d8542) (q (ReplayFast.packedGroup 6 0x474a638515032231c4042803710221e7c05484031a9234d49de8208806f00241cc40318b660ae4a0785c103da16f4003873d06c200ac138837d183e1a841cd93c300b2016c01881fc806b0ae40334033800e3e7a018d13109ee454c064402980a204ec02940258012000a00cc0212806054c3af400f984200fca008b5c801b003c4e8400980320e542ff80090d2a02fa004c019017e0e0c1ca85ff072600844528019006600241c48c1f26fa00ec9e1870d0e7a001c03b85b30dc604741028f970a2a09f46388025001a040c04e40198012004c1c98021114a0e542ff88e3157a2a9c34a800700322ad41028a1f02721ab4557400980420e4c45283950bfe41ac1d5803700521d440108393114a0e542ff906b006a0f7c1c191750756168c2d08041008a00c452393790011011683583ab27f229b2018d06b27861cf40184041a2ea41ac9e1873d11c600c453940298bf61d440108393114a0e542ff906b006a0f7c45983ab278605ec019873d0ac600dc2d0905f0666234442680291f7622e2014c02914261424185403795162a449bc8a8e806b0e542ff839300420bf4452403380fa00840198035006e0bf432485ca806f1a5483580070ed2081201ac395281e16744e8403387262292018c695063200cc10a82c705f60a5c16e4029824a1bcc50740278d061a0401a40258d2a418c15380308043020460c80270052009c9be8037004e1bdc010940f183216cc2dd80c711660d4c5078025142900de0138021281e00dc2db937c806f009c60c802987120ecc46c93f0804f30641c48027157a2ad400f88cf0f0a406455340278042503c2dd88b3183216dc55a8a61013e2a42010c59d00d100660038426801f16842d1802c801b00a424c4009951e032c02440078ece001c2db80190dce002485985bb001e4e5c006400fa61e17e2006c2770d6a1c940318f788013001c393801900121b9c2db806f001a0ff40bc8044801b003400493bc801b002400380190dce16dc0378725008e4e5c11e40098b76001ea078083000e0d6c00387270dce002413b90b31f9a008400d859d151d00263b380070dce00241c0827100190026007875d0ece1c9439383751f9a00848a88e01001100863ae87650e7602ec0fe849500f9003e3ae87670dce5074838802a801b00dc03e4007801e170c3b38765000e1c94013802106ea0104036800d00be013423a804a80431d74373807700410106036800d00be01344f080411ee21f62013c75d0ece1b9c859838104e201ca010d41d00e5003e3ae876700ea0d4c1db806a800f001c0078a9d0e4e0d4c5af400f8e4e009c00783d1004201c457740218e4e009c00c800f07a216ec2db86e7216609dc35a872500f24dcc540801b00420b9c84f82f9047101e61a98aea801f1d9c393800f00e341ac158406f80f640e41c0402784fe1c9c00783d1000e034c39380130e4a1c4437286d9004e01e45e2835316a5009e322802700e201bc03f83b71dc5009e541868d1206231c462887b10f221bc54082f328ba4f045f340078e4e001a007c013001d002e013800b0005021e0db906a801308ec004407380e6047a03dc27720d900dea07807b0b3a00da02bc01700ad002e005882e8107002c13640818016303a03fc00b094101f60058a4e80f7002c98140798016263a03ac00b204101ce0058ae480e3002c5b1406f80162b32036c00b157501ae0058ada80bf002c549405780162772029c00b144101460058a84809b002c531404980162ada021c00b157d00fe0058b70806b002c554402780160ea2011cf85218a17b2010d34b261e17b200ec00b1815004e0058050801b002c0c58c0c800f001c005c057281e0034005805f0b32166c016400d8016017c4e8400b8026527c00e800d00d6015c45283590016017c82b83a31506142c2e086fd0045007600688a506b2007455e400d803a309400580c70a161c9c371800c803b014c4528359002e2ad2009c05700ea01a2007c2ff001d004643c85450c05002e005853d00be015c013801d0022004c015800100423dec2e2402180420bcc01a40138016009c00e80110756015c01f89450026070c118403f8016007401383ab035900461d588b307620edc008403595720ecc51a402180be01344ef401d8042007401f800a80430074013800b00ae503c29e805f156a2a444ed807f0a121a1c1798a4d006a170c53081fb08ea22847cd859702f60e1c01040358d220eac02b940f11660fb41d889e1146e422c380401d80ae0d64452940f0ad6009c005853d003a1a443a28777008600d4322804900362a3c03f8a4a80933af41f18ed28087015c3bb87450cc6285c02f87252942529200ec00b06b222941d5853d0092007498a8072803b0124005805706b22294036940f0ad6009c1d5931500f2002c02b940f0ad6009c9cd805f0b86015c1ac88a5142e1c3479883ab281e451c101804313c200741d78eb706d628d2021c5c30d5a1ce4021917900fa09f44ab807080db012402b8359114a503c2b58027001614f4322806f073a01cc03c85c300da01ea03ec05f00ae451c0e192bf0406508203dc057281e286c1d680c480db002c1ac88a5073a285c386873900da1d74326407980ae07b49cd406d8a1a14f4005802700e6015ca07856b07561ce42e1844300f21ad4021827d04ea0b8c0e1803500d9) (ReplayFast.packedGroup 5 0xf5f0042004c0008005079e000c0154005804e001401080070062044c2d180650016277c0088aaa800b00840038013004e0014015906b001d001600280290706009c00080090042001c39e938d02f6003483588a50e06026c45f8a87152a217c2d18a510de6471423a8a64801b008401380070226168c08d800b802e168401640058042004c18880048003000400e80090042001c00080430026015c1cd88b300a2007c46a87cd278605ec00a802f035d0006004802100260094005836f001a0e6c01585ff00360bcc000864705a20062006c021000e003a005c021000e00349d880090046229489688bf1dfe0d24005402380120084459801320d600ac2ff801b04ee0bcc1c080010c8e2dec011895c805300840099071207a00aa006c0130019003e452809b2a6900260048033004e168c0108003002e00a2004c013000a0084001800713be2af4013800905e6151c55987f3001d00ce0108003000e044a018c003004100a601685a113a1009e01080070086000c02b40239e42043c2f4400d801a0092002c0050041002e00588b314462304509400d8042005c04d88a50736003200dc01b00190056029800b1166002451183bf11b2287a005c00700410016005800386fa004c1cd8005010e000c9ce81731295000e1cd8003278609c47ab8005010e4bdc00a81ed275222cc188873d0bc23d7c3278023193252f4a52810f0b5a45c4a95818f00723c948df80090051008e9dc8000802b071c4a5400585fa0e6c00382711eae0c449e1873d07be001416994a505224e1c087894a800b09c41cd8f571ebe001c17e83df07560c449e1873d002a001433e82d900625294011821509a242a4310872b0301001617e93c3002a3eac4598f5f004e0bf49e180151f560e6c7af800104e23d5c00383df11660c4439e86b11e72013c01990a91362252c0c086bb000a035c2ec826a80670e6c7af805500020bf44598003000e09c47ab83ab06224f0c18e873d06c209fc05885ed00ba0324201802325a600dc18084f1097e26c44088f9702ae106c128809913850056138839b1eae3d7c00382fd07be22cc18893c30e1a1cf43378665002a00c401387f3234a3ce402c905080634d2c2f681fd281d008e0648022804f191473889b0804700f40138061148e0f24528401185e6002480c88c70dfe004432c91b680370bcc9cf8000800f004c01989e100260df47af80350622001c371801b00623d7c1cd93c3007601dc14b85c70d660c3c39e82910661006e7af803100360ae4003873d06c216ec2db802307fa0df418e870d0dc60c4408c802b007a09fc1cd93c30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32922 : (runProg 6 (evenMask 217) (s32922,get4 s32922 0) p32922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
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
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h91 h96 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32922 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4794 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5849 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2577,Z7221,Z2577,Z2577⟩⟩,⟨⟨(R u68 Z173 68),Z3787,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1088,Z1088⟩,⟨(R Z1919 u109 109),(R Z6230 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2754 53),Z7502,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1231 u120 120),(R Z5217 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2082 u120 120),(R Z6567 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2952 57)⟩,⟨⟨Z619,(R (R Z4638 u109 109) u124 124),Z619,Z619⟩,⟨Z1499,(R Z5568 u120 120),Z1499,Z1499⟩,⟨Z2272,Z6934,Z2272,Z2272⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R (R Z4811 u14 14) u78 78) u91 91),Z917,Z917⟩,⟨(R Z1764 u114 114),Z5982,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2662,(R Z7292 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z228,Z3827,Z228,Z228⟩,⟨Z1116,(R (R Z4888 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1969,Z6318,Z1969,Z1969⟩,⟨(R u53 Z2817 53),(R Z7651 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4082,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u28 Z1300 28),Z5354,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u46 Z2154 46),Z6655,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3014 57)⟩,⟨⟨Z710,(R (R Z4733 u14 14) u78 78),Z710,Z710⟩,⟨Z1544,(R (R Z5684 u109 109) u124 124),Z1544,Z1544⟩,⟨(R u46 Z2354 46),(R Z7026 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4840 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z6061,Z1816,Z1816⟩,⟨Z2689,Z7386,Z2689,Z2689⟩⟩,⟨⟨Z302,Z3874,Z302,Z302⟩,⟨Z1146,Z4914,Z1146,Z1146⟩,⟨Z2009,Z6402,Z2009,Z2009⟩,⟨(R Z2883 u64 64),(R Z7687 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z517,(R Z4298 u120 120),Z517,Z517⟩,⟨(R u28 Z1347 28),Z5401,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2210 u47 47),Z6781,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3180 u64 64)⟩,⟨⟨Z739,(R (R Z4750 u14 14) u78 78),Z739,Z739⟩,⟨Z1564,(R Z5755 u114 114),Z1564,Z1564⟩,⟨(R u111 Z2446 111),Z7087,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z7452 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3982 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R Z5065 u109 109),Z1178,Z1178⟩,⟨Z2042,Z6474,Z2042,Z2042⟩,⟨(R u121 Z2934 121),(R Z7790 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4475,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R (R Z5478 u91 91) u124 124),Z1447,Z1447⟩,⟨Z2239,Z6884,Z2239,Z2239⟩,(R u111 Z3245 111)⟩,⟨⟨(R u32 Z766 32),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5786 u124 124),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u111 Z2489 111),Z7179,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z879,(R (R Z4798 u14 14) u78 78),Z879,Z879⟩,⟨Z1712,(R (R Z5860 u114 114) u124 124),Z1712,Z1712⟩,⟨Z2623,(R Z7237 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3793,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1098,Z1098⟩,⟨(R u46 Z1935 46),Z6246,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2758 53),(R Z7566 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5232 u124 124),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6600 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z623 u14 14),(R Z4674 u114 114),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1504 32),Z5662,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2290,Z6944,Z2290,Z2290⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R Z4816 u14 14) u78 78),Z938,Z938⟩,⟨Z1782,Z5998,Z1782,Z1782⟩,⟨Z2667,Z7301,Z2667,Z2667⟩⟩,⟨⟨(R Z253 u14 14),Z3831,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1120,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1120,Z1120⟩,⟨(R Z1974 u110 110),Z6342,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2821 53),(R Z7659 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z470,(R Z4130 u91 91),Z470,Z470⟩,⟨Z1320,Z5358,Z1320,Z1320⟩,⟨Z2176,(R Z6686 u64 64),Z2176,Z2176⟩,(R u121 Z3039 121)⟩,⟨⟨Z717,(R (R Z4737 u14 14) u78 78),Z717,Z717⟩,⟨(R (R Z1552 u78 78) u96 96),Z5691,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2362 46),Z7038,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3696,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4844 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z6094,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2715 u114 114) u120 120),Z7411,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z321,Z3879,Z321,Z321⟩,⟨Z1158,Z5007,Z1158,Z1158⟩,⟨Z2013,Z6418,Z2013,Z2013⟩,⟨(R u57 Z2917 57),Z7743,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z526,(R Z4314 u91 91),Z526,Z526⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5430 u91 91),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u111 Z2220 111),(R Z6817 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3206⟩,⟨⟨(R u111 Z744 111),(R (R Z4756 u14 14) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1568,(R Z5763 u109 109),Z1568,Z1568⟩,⟨(R u111 (R Z2450 u109 109) 111),(R Z7117 u64 64),(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R Z6166 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z7460 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R Z5092 u91 91),Z1182,Z1182⟩,⟨Z2055,(R Z6491 u64 64),Z2055,Z2055⟩,⟨(R u121 Z2939 121),(R Z7802 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1471,Z1471⟩,⟨Z2247,Z6901,Z2247,Z2247⟩,(R u111 Z3257 111)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4779 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5804 u114 114) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2499,Z7186,Z2499,Z2499⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z888,(R (R (R Z4803 u14 14) u78 78) u91 91),Z888,Z888⟩,⟨Z1736,Z5914,Z1736,Z1736⟩,⟨Z2645,Z7263,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1103,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1103,Z1103⟩,⟨(R u46 Z1944 46),Z6274,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2787 117),(R Z7596 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5311 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6622,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2999⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4682 u114 114) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1511 32),(R Z5666 u114 114),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2294 u124 124),(R Z6970 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R (R (R Z4820 u14 14) u78 78) u114 114),Z950,Z950⟩,⟨Z1791,Z6022,Z1791,Z1791⟩,⟨Z2672,Z7334,Z2672,Z2672⟩⟩,⟨⟨(R Z275 u78 78),Z3854,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,(R (R Z4896 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1984,Z6361,Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z7668,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4182,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1336 u92 92),Z5373,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2183 u110 110),Z6719,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z731 u47 47),(R (R Z4742 u14 14) u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u32 Z1556 32),(R (R Z5695 u114 114) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2432 111),Z7053,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4848 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z6106,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z7426,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1163,(R Z5036 u114 114),Z1163,Z1163⟩,⟨(R u111 Z2021 111),Z6442,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2922 57),(R Z7758 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4354 u91 91) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5461 u91 91) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2224,Z6839,Z2224,Z2224⟩,Z3211⟩,⟨⟨Z748,(R (R (R Z4760 u14 14) u78 78) u109 109),Z748,Z748⟩,⟨Z1594,Z5769,Z1594,Z1594⟩,⟨(R u46 Z2467 46),Z7150,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z7468,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4003 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1191 32),Z5176,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2061,Z6537,Z2061,Z2061⟩,⟨(R u121 Z2944 121),(R Z7817 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4558 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,(R Z5508 u91 91),Z1478,Z1478⟩,⟨Z2255,Z6909,Z2255,Z2255⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4784 u14 14) u78 78) u91 91),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1620 32),(R (R Z5826 u109 109) u114 114),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7193,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u114 114),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1760,Z5966,Z1760,Z1760⟩,⟨Z2658,Z7272,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1110,(R (R Z4884 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1957,Z6302,Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R Z7632 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5326 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6646,Z2138,Z2138⟩,(R u57 Z3010 57)⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨(R Z1525 u14 14),Z5675,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u46 Z2349 46),(R Z7000 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3682,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4824 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨Z2679,Z7365,Z2679,Z2679⟩⟩,⟨⟨(R Z280 u78 78),Z3861,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1129,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1129,Z1129⟩,⟨Z2004,Z6378,Z2004,Z2004⟩,⟨(R Z2857 u120 120),Z7676,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨(R Z1340 u92 92),(R Z5382 u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2187 u110 110),(R Z6747 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u111 Z735 111),(R (R Z4746 u14 14) u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1560 32),(R Z5704 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2436 111),Z7074,(R u111 Z2436 111),(R u111 Z2436 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R (R Z4852 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z6122,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z7433 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z333,(R Z3963 u124 124),Z333,Z333⟩,⟨Z1172,(R Z5048 u124 124),Z1172,Z1172⟩,⟨Z2032,Z6458,Z2032,Z2032⟩,⟨(R u121 Z2930 121),Z7770,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4382,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5469 u91 91) u120 120),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u111 Z2232 111),(R Z6862 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z752,(R (R (R Z4764 u14 14) u78 78) u120 120),Z752,Z752⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5779 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2485 111),Z7165,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z6206,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z7478 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4010 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1209,(R Z5188 u120 120),Z1209,Z1209⟩,⟨Z2078,Z6549,Z2078,Z2078⟩,⟨(R u57 Z2948 57),(R Z7832 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4579 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1495,Z5535,Z1495,Z1495⟩,⟨Z2267,Z6923,Z2267,Z2267⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z4790 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5837 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7200,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R (R Z4795 u14 14) u78 78) u120 120),Z859,Z859⟩,⟨(R u65 Z1700 65),(R (R Z5854 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z7226 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3789,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1090,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1090,Z1090⟩,⟨Z1924,Z6234,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z7510,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4022 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5219 u91 91) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2083,(R Z6568 u64 64),Z2083,Z2083⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z620 u14 14),(R Z4650 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1500,(R Z5585 u124 124),Z1500,Z1500⟩,⟨Z2279,Z6937,Z2279,Z2279⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R (R Z4812 u14 14) u78 78) u91 91),Z922,Z922⟩,⟨Z1765,Z5989,Z1765,Z1765⟩,⟨Z2663,Z7295,Z2663,Z2663⟩⟩,⟨⟨(R Z249 u14 14),Z3828,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1117,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1117,Z1117⟩,⟨(R Z1971 u110 110),Z6322,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),Z7654,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4104,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u28 Z1302 28),(R Z5355 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2164,Z6666,Z2164,Z2164⟩,(R u57 Z3015 57)⟩,⟨⟨Z711,(R (R Z4734 u14 14) u78 78),Z711,Z711⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5685 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2356 46),(R Z7030 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z6074,Z1817,Z1817⟩,⟨Z2690,(R Z7387 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z303,Z3875,Z303,Z303⟩,⟨Z1151,(R Z4956 u91 91),Z1151,Z1151⟩,⟨Z2010,Z6409,Z2010,Z2010⟩,⟨(R Z2884 u64 64),Z7735,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z518,(R Z4302 u124 124),Z518,Z518⟩,⟨(R u28 Z1349 28),(R (R Z5423 u91 91) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2212 u47 47),Z6785,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3197⟩,⟨⟨(R u111 Z740 111),(R (R Z4752 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1565,Z5756,Z1565,Z1565⟩,⟨(R u111 Z2447 111),Z7093,(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R (R Z4857 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z7455,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3984 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,Z5066,Z1179,Z1179⟩,⟨Z2044,Z6486,Z2044,Z2044⟩,⟨(R u121 Z2936 121),(R Z7796 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R Z4490 u114 114),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1450,(R Z5479 u91 91),Z1450,Z1450⟩,⟨Z2242,Z6885,Z2242,Z2242⟩,(R u111 Z3247 111)⟩,⟨⟨(R u32 Z768 32),(R (R Z4773 u14 14) u78 78),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1608 32),(R (R Z5790 u109 109) u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2490 111),Z7180,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R (R Z4799 u14 14) u78 78) u91 91),Z882,Z882⟩,⟨Z1729,(R Z5864 u120 120),Z1729,Z1729⟩,⟨Z2634,(R Z7256 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3794,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1099,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1099,Z1099⟩,⟨Z1937,Z6253,Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z7576,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4031 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5274 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z6602,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z637,(R Z4676 u114 114),Z637,Z637⟩,⟨Z1505,Z5663,Z1505,Z1505⟩,⟨(R Z2291 u124 124),(R Z6945 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z4817 u14 14) u78 78),Z940,Z940⟩,⟨Z1787,Z6002,Z1787,Z1787⟩,⟨Z2668,Z7302,Z2668,Z2668⟩⟩,⟨⟨(R Z254 u14 14),Z3835,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1122,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1122,Z1122⟩,⟨(R Z1975 u110 110),(R Z6346 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2822 53),Z7665,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z476,(R Z4166 u114 114),Z476,Z476⟩,⟨Z1322,Z5366,Z1322,Z1322⟩,⟨Z2177,(R Z6710 u64 64),Z2177,Z2177⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z719,(R (R Z4739 u14 14) u78 78),Z719,Z719⟩,⟨Z1553,Z5692,Z1553,Z1553⟩,⟨(R u46 Z2365 46),Z7047,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u28 (R u4 Z984 4) 28),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R u4 Z1827 4),(R Z6098 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7422 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z322,Z3880,Z322,Z322⟩,⟨Z1160,Z5022,Z1160,Z1160⟩,⟨(R u111 Z2014 111),Z6422,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2918 57),(R Z7747 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z532,(R Z4330 u91 91),Z532,Z532⟩,⟨(R u28 Z1396 28),(R Z5454 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u111 Z2221 111),Z6823,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3207 u110 110)⟩,⟨⟨Z745,(R (R Z4757 u14 14) u78 78),Z745,Z745⟩,⟨Z1571,(R (R Z5765 u109 109) u124 124),Z1571,Z1571⟩,⟨(R u111 (R Z2451 u109 109) 111),Z7132,(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3743,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R (R Z4861 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z7462,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),(R Z5093 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2056,(R Z6492 u64 64),Z2056,Z2056⟩,⟨(R u121 Z2940 121),Z7806,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),Z4514,(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1473,(R (R Z5500 u91 91) u124 124),Z1473,Z1473⟩,⟨Z2248,Z6902,Z2248,Z2248⟩,Z3259⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4780 u14 14) u78 78) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u32 Z1614 32),(R Z5818 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2500,(R Z7187 u64 64),Z2500,Z2500⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R (R (R Z4804 u14 14) u78 78) u91 91),Z895,Z895⟩,⟨Z1738,Z5954,Z1738,Z1738⟩,⟨Z2646,(R Z7264 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3800,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1104,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1104,Z1104⟩,⟨Z1947,Z6286,Z1947,Z1947⟩,⟨(R u117 Z2788 117),Z7599,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5316 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z6626 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4683 u114 114) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1513 32),(R Z5669 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2302 46),Z6973,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R (R Z4821 u14 14) u78 78),Z956,Z956⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨Z2675,Z7341,Z2675,Z2675⟩⟩,⟨⟨(R Z276 u78 78),Z3858,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1126,(R (R Z4897 u14 14) u78 78),Z1126,Z1126⟩,⟨(R Z1998 u47 47),Z6362,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2846 117),Z7671,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z490,(R Z4196 u91 91),Z490,Z490⟩,⟨(R Z1337 u92 92),(R Z5374 u109 109),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2184 u110 110),Z6725,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z732,(R (R (R Z4743 u14 14) u78 78) u109 109),Z732,Z732⟩,⟨(R u32 Z1557 32),(R Z5698 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2433 111),Z7062,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u28 (R u4 Z990 4) 28),(R (R Z4849 u14 14) u78 78),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z7428,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z329,Z3884,Z329,Z329⟩,⟨Z1164,(R Z5042 u114 114),Z1164,Z1164⟩,⟨(R u111 Z2023 111),(R Z6446 u64 64),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2927 57),Z7761,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4358 u91 91) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5464 u91 91),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u111 Z2226 111),Z6843,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u111 Z749 111),(R (R Z4761 u14 14) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1595,Z5772,Z1595,Z1595⟩,⟨(R u46 Z2469 46),Z7156,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4865 u14 14) u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z6186,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z7472,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4005 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),(R (R Z5179 u114 114) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2065,Z6541,Z2065,Z2065⟩,⟨(R u121 Z2945 121),Z7821,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4562,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,Z5521,Z1479,Z1479⟩,⟨Z2259,Z6911,Z2259,Z2259⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4785 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5830 u109 109),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7194,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u114 114),(R (R (R Z4808 u14 14) u78 78) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1761 u114 114),Z5970,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2659,(R Z7277 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3808,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1113,Z1113⟩,⟨Z1962,Z6309,Z1962,Z1962⟩,⟨(R u53 Z2808 53),Z7646,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4042 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u91 91),Z5330,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2147 46),(R Z6650 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3011 57)⟩,⟨⟨Z706,(R Z4714 u120 120),Z706,Z706⟩,⟨Z1531,(R Z5677 u124 124),Z1531,Z1531⟩,⟨(R u46 Z2350 46),(R Z7008 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3683,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4825 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,Z6046,Z1813,Z1813⟩,⟨Z2681,Z7368,Z2681,Z2681⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1134,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1134,Z1134⟩,⟨(R u111 Z2005 111),Z6382,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2878,(R Z7677 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4266,Z512,Z512⟩,⟨(R u28 Z1343 28),(R Z5387 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2188 u110 110),Z6762,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z736,(R (R (R Z4747 u14 14) u78 78) u120 120),Z736,Z736⟩,⟨(R u32 Z1561 32),(R Z5732 u114 114),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 Z2437 111),Z7076,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3730,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z6129,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z7447,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,(R (R Z3976 u14 14) u78 78),Z334,Z334⟩,⟨Z1174,(R Z5054 u124 124),Z1174,Z1174⟩,⟨Z2033,Z6462,Z2033,Z2033⟩,⟨(R u121 Z2931 121),Z7782,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4406 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u28 Z1409 28),(R Z5471 u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u111 Z2233 111),(R Z6868 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R Z3237 u47 47)⟩,⟨⟨Z758,(R (R (R Z4765 u14 14) u78 78) u124 124),Z758,Z758⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5780 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 Z2486 111),(R Z7172 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R (R Z4869 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6210,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z7481,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4013 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,(R Z5208 u91 91),Z1211,Z1211⟩,⟨(R Z2079 u120 120),Z6561,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2949 57),(R Z7836 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z599,(R Z4610 u124 124),Z599,Z599⟩,⟨Z1496,(R Z5538 u120 120),Z1496,Z1496⟩,⟨Z2268,Z6924,Z2268,Z2268⟩,Z3317⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R Z5838 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R (R (R Z4796 u14 14) u78 78) u124 124),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5855 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7229,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3791,Z175,Z175⟩,⟨Z1093,(R (R Z4874 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1928,Z6238,Z1928,Z1928⟩,⟨(R u53 Z2756 53),(R Z7511 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,(R (R (R Z4026 u14 14) u78 78) u114 114),Z387,Z387⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5220 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6578,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z621 u14 14),(R Z4652 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1501 32),(R Z5657 u114 114),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2281,Z6938,Z2281,Z2281⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R (R Z4814 u14 14) u78 78),Z928,Z928⟩,⟨Z1770,Z5990,Z1770,Z1770⟩,⟨Z2665,Z7298,Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3829,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1118,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1118,Z1118⟩,⟨(R Z1972 u110 110),Z6326,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),Z7655,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,(R Z4110 u124 124),Z464,Z464⟩,⟨Z1305,Z5356,Z1305,Z1305⟩,⟨Z2166,(R Z6670 u64 64),Z2166,Z2166⟩,(R u121 Z3036 121)⟩,⟨⟨Z713,(R (R Z4735 u14 14) u78 78),Z713,Z713⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5686 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2359 46),(R Z7036 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u28 (R u4 Z978 4) 28),(R (R Z4842 u14 14) u78 78),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7397 u64 64),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z304,Z3876,Z304,Z304⟩,⟨Z1153,Z4991,Z1153,Z1153⟩,⟨(R u111 Z2011 111),Z6410,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2885 u64 64),Z7736,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z520,(R Z4303 u124 124),Z520,Z520⟩,⟨Z1358,(R (R Z5428 u91 91) u124 124),Z1358,Z1358⟩,⟨(R Z2215 u47 47),Z6787,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3199⟩,⟨⟨(R u111 Z741 111),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1566,(R Z5758 u124 124),Z1566,Z1566⟩,⟨(R u111 (R Z2448 u109 109) 111),Z7109,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),(R (R Z4858 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z7456,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3988 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,Z5071,Z1180,Z1180⟩,⟨Z2050,(R Z6489 u64 64),Z2050,Z2050⟩,⟨(R u121 Z2937 121),Z7797,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4498 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,(R (R Z5487 u91 91) u109 109),Z1469,Z1469⟩,⟨Z2243,Z6886,Z2243,Z2243⟩,(R u111 Z3254 111)⟩,⟨⟨(R u32 Z778 32),(R (R Z4777 u14 14) u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1609 32),(R (R Z5793 u109 109) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2497,Z7182,Z2497,Z2497⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R (R (R Z4801 u14 14) u78 78) u91 91),Z885,Z885⟩,⟨Z1734,(R Z5866 u124 124),Z1734,Z1734⟩,⟨Z2635,Z7259,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3795,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1100,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1100,Z1100⟩,⟨(R u46 Z1939 46),Z6266,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2762 53),(R Z7577 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4032 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5281 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6606,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z639,(R (R Z4678 u114 114) u120 120),Z639,Z639⟩,⟨Z1507,(R Z5664 u109 109),Z1507,Z1507⟩,⟨(R Z2292 u124 124),(R Z6958 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R (R Z4818 u14 14) u78 78) u109 109),Z941,Z941⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨Z2670,Z7305,Z2670,Z2670⟩⟩,⟨⟨Z264,Z3837,Z264,Z264⟩,⟨Z1123,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1123,Z1123⟩,⟨(R Z1976 u110 110),(R Z6348 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7666 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z482,(R Z4174 u120 120),Z482,Z482⟩,⟨Z1331,Z5368,Z1331,Z1331⟩,⟨Z2178,(R Z6712 u64 64),Z2178,Z2178⟩,(R u28 Z3072 28)⟩,⟨⟨Z722,(R (R Z4740 u14 14) u78 78),Z722,Z722⟩,⟨(R u32 Z1554 32),(R Z5693 u114 114),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7051,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z6100 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7424,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,⟨Z1161,Z5027,Z1161,Z1161⟩,⟨(R u111 Z2018 111),Z6426,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2919 57),(R Z7753 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4338 u91 91) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u28 Z1398 28),(R Z5455 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u111 Z2222 111),Z6827,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u111 Z746 111),(R (R Z4758 u14 14) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1572,(R Z5766 u109 109),Z1572,Z1572⟩,⟨Z2454,(R Z7136 u64 64),Z2454,Z2454⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3746,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z6174,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z7466,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3994 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R Z5161 u120 120),Z1186,Z1186⟩,⟨Z2058,Z6533,Z2058,Z2058⟩,⟨(R u121 Z2942 121),(R Z7807 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4542 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,(R Z5501 u91 91),Z1474,Z1474⟩,⟨Z2253,Z6905,Z2253,Z2253⟩,Z3293⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4781 u14 14) u78 78) u124 124),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5821 u109 109),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2506 u110 110),Z7189,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z901,Z901⟩,⟨Z1743,Z5958,Z1743,Z1743⟩,⟨Z2648,Z7265,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1105,Z1105⟩,⟨Z1951,Z6294,Z1951,Z1951⟩,⟨(R u117 Z2789 117),(R Z7604 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5317 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u109 109),Z6630,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4686 u114 114),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1515 32),Z5670,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2304 46),Z6976,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),(R (R (R Z4822 u14 14) u78 78) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1802,Z6034,Z1802,Z1802⟩,⟨Z2677,(R Z7342 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z277,Z3859,Z277,Z277⟩,⟨Z1127,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1127,Z1127⟩,⟨(R Z2001 u47 47),Z6366,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),(R Z7672 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4238 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1338 u92 92),(R Z5376 u114 114),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2185 u110 110),(R Z6730 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z733,(R (R Z4744 u14 14) u78 78),Z733,Z733⟩,⟨(R u32 Z1558 32),(R Z5699 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2434 111),(R Z7067 u64 64),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R Z4850 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z7429,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,Z3885,Z330,Z330⟩,⟨Z1165,(R (R Z5044 u114 114) u124 124),Z1165,Z1165⟩,⟨Z2026,Z6453,Z2026,Z2026⟩,⟨(R u57 Z2928 57),(R Z7762 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4362 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u28 Z1403 28),(R (R Z5467 u91 91) u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u111 Z2228 111),(R Z6847 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u111 Z750 111),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1599,(R Z5774 u114 114),Z1599,Z1599⟩,⟨Z2472,Z7161,Z2472,Z2472⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R (R Z4866 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z6193,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z7474,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4007 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R Z5183 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2071,Z6545,Z2071,Z2071⟩,⟨Z2946,(R Z7822 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),Z4570,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,Z5525,Z1481,Z1481⟩,⟨Z2264,(R Z6916 u64 64),Z2264,Z2264⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z811,(R (R Z4787 u14 14) u78 78),Z811,Z811⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5835 u109 109) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7196,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u114 114),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1762 u114 114),Z5974,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2660,Z7281,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3823,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1114,Z1114⟩,⟨Z1963,Z6310,Z1963,Z1963⟩,⟨(R u53 Z2809 53),Z7647,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4043 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5336 u120 120),Z1288,Z1288⟩,⟨(R u46 Z2149 46),Z6653,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3012 57)⟩,⟨⟨Z707,(R Z4722 u124 124),Z707,Z707⟩,⟨Z1533,(R Z5680 u109 109),Z1533,Z1533⟩,⟨(R u46 Z2351 46),(R Z7015 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4838 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨Z2683,(R Z7369 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z1135,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1135,Z1135⟩,⟨Z2007,Z6394,Z2007,Z2007⟩,⟨(R Z2880 u64 64),Z7680,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z514,(R Z4290 u114 114),Z514,Z514⟩,⟨(R u28 Z1344 28),(R (R Z5391 u109 109) u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2189,(R Z6763 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z737,(R (R (R Z4748 u14 14) u78 78) u124 124),Z737,Z737⟩,⟨(R u32 Z1562 32),Z5737,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2444 111),Z7080,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z4854 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6130,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z7448,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3978 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,Z5061,Z1176,Z1176⟩,⟨Z2035,Z6466,Z2035,Z2035⟩,⟨(R u121 Z2932 121),Z7785,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4410 u124 124),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5472 u91 91),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u111 Z2234 111),(R Z6873 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u32 Z764 32),(R (R Z4766 u14 14) u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1603 u96 96),Z5781,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u111 Z2487 111),Z7173,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6214,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),(R Z7482 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4015 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),(R Z5212 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2080 u120 120),Z6562,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2950 57),(R Z7842 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z612,(R (R Z4626 u109 109) u114 114),Z612,Z612⟩,⟨Z1497,(R Z5548 u124 124),Z1497,Z1497⟩,⟨Z2269,Z6926,Z2269,Z2269⟩,Z3319⟩,⟨⟨(R u65 Z845 65),(R (R Z4792 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5843 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7215,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,(R (R Z4797 u14 14) u78 78),Z877,Z877⟩,⟨Z1706,(R (R Z5858 u114 114) u120 120),Z1706,Z1706⟩,⟨Z2613,Z7232,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3792,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1097,(R (R Z4875 u14 14) u78 78),Z1097,Z1097⟩,⟨(R u46 Z1933 46),Z6242,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2757 53),(R Z7530 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4027 u14 14) u78 78) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5221 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z6594,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z622 u14 14),(R Z4662 u124 124),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1502 32),(R Z5660 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2289 u124 124),Z6940,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z4815 u14 14) u78 78),Z935,Z935⟩,⟨Z1773,Z5994,Z1773,Z1773⟩,⟨Z2666,Z7299,Z2666,Z2666⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨Z1119,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1119,Z1119⟩,⟨Z1973,Z6330,Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z7658,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4126,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1319,(R Z5357 u114 114),Z1319,Z1319⟩,⟨Z2171,Z6682,Z2171,Z2171⟩,(R u121 Z3037 121)⟩,⟨⟨Z716,(R (R (R Z4736 u14 14) u78 78) u91 91),Z716,Z716⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5687 u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2360 46),Z7037,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z6082,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7410 u64 64),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z307,Z3877,Z307,Z307⟩,⟨Z1157,Z4992,Z1157,Z1157⟩,⟨(R u111 Z2012 111),Z6414,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2914 57),(R Z7740 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z523,Z4306,Z523,Z523⟩,⟨Z1367,(R Z5429 u91 91),Z1367,Z1367⟩,⟨(R u111 Z2216 111),(R Z6792 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R Z3205 u110 110)⟩,⟨⟨Z743,(R (R Z4754 u14 14) u78 78),Z743,Z743⟩,⟨Z1567,(R Z5761 u109 109),Z1567,Z1567⟩,⟨(R u111 (R Z2449 u109 109) 111),Z7116,(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z4859 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z7459,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5081,Z1181,Z1181⟩,⟨Z2052,(R Z6490 u64 64),Z2052,Z2052⟩,⟨(R u121 Z2938 121),Z7801,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R Z4502 u124 124),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1470,(R (R Z5494 u91 91) u114 114),Z1470,Z1470⟩,⟨Z2245,(R Z6900 u64 64),Z2245,Z2245⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4778 u14 14) u78 78) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5802 u114 114),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2498,Z7183,Z2498,Z2498⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R (R Z4802 u14 14) u78 78) u91 91),Z887,Z887⟩,⟨Z1735,(R (R Z5869 u120 120) u124 124),Z1735,Z1735⟩,⟨Z2639,Z7260,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3797,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1102,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1102,Z1102⟩,⟨(R u46 Z1942 46),Z6270,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2763 53),Z7595,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5308 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z646 u78 78),(R (R Z4679 u114 114) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1509,Z5665,Z1509,Z1509⟩,⟨(R Z2293 u124 124),Z6964,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z944,(R (R Z4819 u14 14) u78 78),Z944,Z944⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨Z2671,(R Z7306 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z270,Z3841,Z270,Z270⟩,⟨Z1124,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1124,Z1124⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7667,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4178 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1335 u92 92),(R Z5370 u124 124),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2182,Z6716,Z2182,Z2182⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z728 u47 47),(R (R Z4741 u14 14) u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1555 32),(R (R Z5694 u114 114) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R Z2374 u14 14) 46),(R Z7052 u64 64),(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u28 (R u4 Z987 4) 28),(R (R Z4847 u14 14) u78 78),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R u4 Z1831 4),Z6102,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7425,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z327,Z3882,Z327,Z327⟩,⟨Z1162,(R (R Z5033 u109 109) u124 124),Z1162,Z1162⟩,⟨(R u111 Z2020 111),Z6430,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2920 57),Z7754,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z541,(R (R Z4346 u91 91) u114 114),Z541,Z541⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5456 u91 91) u109 109),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2223,(R Z6828 u64 64),Z2223,Z2223⟩,(R Z3209 u110 110)⟩,⟨⟨(R u111 Z747 111),(R (R Z4759 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1593,(R Z5767 u109 109),Z1593,Z1593⟩,⟨(R u46 Z2465 46),Z7139,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R (R Z4863 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z7467 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4002 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1190 32),(R Z5162 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2060,Z6534,Z2060,Z2060⟩,⟨(R u121 Z2943 121),Z7810,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4554,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R (R Z5507 u91 91) u124 124),Z1476,Z1476⟩,⟨Z2254,Z6908,Z2254,Z2254⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4783 u14 14) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5823 u109 109) u114 114),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2507,Z7190,Z2507,Z2507⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,(R (R (R Z4806 u14 14) u78 78) u91 91),Z911,Z911⟩,⟨Z1749,Z5962,Z1749,Z1749⟩,⟨Z2649,Z7266,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1107,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1107,Z1107⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7622 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5318 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6634,Z2136,Z2136⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4695 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R Z5674 u114 114),Z1518,Z1518⟩,⟨(R Z2321 u47 47),(R Z6981 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3680,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R (R Z4823 u14 14) u78 78) u124 124),Z966,Z966⟩,⟨Z1805,Z6038,Z1805,Z1805⟩,⟨Z2678,(R Z7361 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R Z279 u78 78),Z3860,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1128,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1128,Z1128⟩,⟨(R Z2003 u47 47),Z6374,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),Z7673,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4254 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1339,(R Z5379 u124 124),Z1339,Z1339⟩,⟨Z2186,Z6733,Z2186,Z2186⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z734,(R (R (R Z4745 u14 14) u78 78) u114 114),Z734,Z734⟩,⟨(R u32 Z1559 32),(R (R Z5702 u120 120) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 Z2435 111),Z7070,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6118,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z7432,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,⟨Z1167,(R Z5045 u114 114),Z1167,Z1167⟩,⟨Z2030,Z6454,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z7768 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R Z4366 u91 91),Z546,Z546⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5468 u91 91),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2230,(R Z6855 u64 64),Z2230,Z2230⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u111 Z751 111),(R (R Z4763 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5776 u114 114) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7162 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R Z4867 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z6198,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z7477,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4008 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1205,(R Z5184 u124 124),Z1205,Z1205⟩,⟨(R Z2077 u120 120),Z6546,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2947 57),(R Z7826 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4578 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,(R Z5528 u120 120),Z1485,Z1485⟩,⟨Z2266,Z6917,Z2266,Z2266⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z4789 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5836 u109 109) u124 124),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7197,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z916 u114 114),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1763 u114 114),Z5978,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2661,(R Z7282 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z225,Z3826,Z225,Z225⟩,⟨Z1115,(R (R Z4887 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1966,Z6314,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z7650,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R (R Z4046 u14 14) u78 78),Z436,Z436⟩,⟨(R u28 Z1299 28),Z5353,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2151,Z6654,Z2151,Z2151⟩,(R u57 Z3013 57)⟩,⟨⟨Z708,(R Z4726 u124 124),Z708,Z708⟩,⟨Z1535,(R (R Z5681 u109 109) u114 114),Z1535,Z1535⟩,⟨(R u46 Z2353 46),(R Z7021 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R (R Z4839 u14 14) u78 78),Z970,Z970⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨Z2684,(R Z7382 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z301,Z3873,Z301,Z301⟩,⟨Z1137,(R (R Z4903 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u111 Z2008 111),(R Z6398 u64 64),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2881 u64 64),(R Z7681 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z515,(R Z4291 u114 114),Z515,Z515⟩,⟨(R u28 Z1346 28),(R Z5399 u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,Z3158⟩,⟨⟨(R u111 Z738 111),(R (R Z4749 u14 14) u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1563 32),(R Z5749 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 Z2445 111),(R Z7081 u64 64),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6134,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z7451,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3979 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,Z5064,Z1177,Z1177⟩,⟨Z2038,Z6470,Z2038,Z2038⟩,⟨(R u121 Z2933 121),(R Z7786 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4414,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u28 Z1418 28),(R Z5474 u91 91),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2235,(R Z6883 u64 64),Z2235,Z2235⟩,Z3244⟩,⟨⟨Z765,(R (R Z4767 u14 14) u78 78),Z765,Z765⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5783 u120 120) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u111 Z2488 111),Z7176,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3786,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,(R (R Z4871 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6226,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z7488 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4016 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5213 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2081 u120 120),(R Z6565 u64 64),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2951 57)⟩,⟨⟨Z615,(R (R Z4634 u109 109) u120 120),Z615,Z615⟩,⟨Z1498,(R (R Z5563 u109 109) u124 124),Z1498,Z1498⟩,⟨Z2270,(R Z6931 u64 64),Z2270,Z2270⟩,Z3323⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7220,Z2576,Z2576⟩,Z3582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32922 ok32922)
