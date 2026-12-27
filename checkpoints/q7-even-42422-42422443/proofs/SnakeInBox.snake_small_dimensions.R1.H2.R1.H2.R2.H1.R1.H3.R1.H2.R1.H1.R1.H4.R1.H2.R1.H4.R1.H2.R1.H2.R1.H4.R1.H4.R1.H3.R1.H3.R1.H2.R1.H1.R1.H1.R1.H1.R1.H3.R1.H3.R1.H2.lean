import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37371 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522863) (lf 104464745218086) (lf 90119)) (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 1080989262411497556) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 6936669404126758780942) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 114362497499206) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 131948912164910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139655) (lf 1044959918052671508) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974509) (lf 82473304375316) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 810742499852582956) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 16845684774) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 7010591492808599076886) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894357) (lf 15033475168) (lf 12684894357) (lf 12684894357)) (node (lf 9150418326558640242840) (lf 15033172052) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123160269373654) (lf 1859676) (lf 123160269373654) (lf 123160269373654)) (node (lf 210015244697710) (lf 101165807632416) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1335431) (lf 3359035) (lf 114361021104176) (lf 1335431)) (node (lf 7046766629) (lf 1008900880974069804) (lf 7046766629) (lf 7046766629)) (node (lf 1035937878814244998) (lf 8486511200076538052698) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404841) (lf 7969732108252646506510) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206988890263601156) (lf 3539303) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1450033) (lf 1080987063388209198) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 10067140630) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 6494001592850987663380) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 119855693643822) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 9372062982216054931510) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 124809469427768) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 14899396630) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228079639) (lf 17046741118) (lf 4228079639) (lf 4228079639)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709958062288) (lf 82472767504396) (lf 123709958062288) (lf 123709958062288)) (node (lf 3514795) (lf 118757993938976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 3162439) (lf 118759604551736) (lf 1613957)) (node (lf 3959791659) (lf 8855473077860397006892) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 124803965747212) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 7010591488410552565774) (lf 893003) (lf 893003))) (node (node (lf 9597698182) (lf 3359091) (lf 9597698182) (lf 9597698182)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1022424878290599968) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 103364025614356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893717) (lf 1116991671687872519) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669463) (lf 1144016568389845050) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 972881979761164350) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781943) (lf 104463939911706) (lf 16577781943) (lf 16577781943))) (node (node (lf 2617548835) (lf 139646903238740) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 139654083887216) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 828739303424589836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 7010591500505180471332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3473749) (lf 127555966140476) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1116994970222805038) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 1044959917650018318) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 107761669537806) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 8855464075059188760628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762089264516544363790356) (lf 124805576359972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007267) (lf 999883789738131478) (lf 2007267) (lf 2007267))) (node (node (lf 6107389979) (lf 638981) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136281) (lf 9150593969139103825978) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 15235334214) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521933496) (lf 6789149504627947126816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125905424130211) (lf 1035951066443415559) (lf 125905424130211) (lf 125905424130211)) (node (lf 139650796044470) (lf 1080987063388209230) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798886) (lf 7969660050658608447502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 6789194543922755797030) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 14899527718) (lf 286731)) (node (lf 819747502366670982) (lf 11543363628) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11953940565910847266820) (lf 1117024657037197396) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66528037642341) (lf 6125039686479826386958) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3408225) (lf 127556637229126) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 123151745450030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 1022407285433204758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941677) (lf 6789122476433113088020) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 1008906378532208694) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 1022431476434206768) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 7969840199041750106134) (lf 958549) (lf 958549))) (node (node (lf 87971266199692) (lf 15301640199) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638710399003) (lf 16643981396) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 1859806) (lf 1843297) (lf 1843297)) (node (lf 1720444884563640382) (lf 103364830920736) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597579) (lf 3506491) (lf 127555160834096) (lf 1597579)) (node (lf 11342766245) (lf 963864884029325356) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9150621008329054142554) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 7010510423617259749390) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11610988683) (lf 3309929) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688745) (lf 100067638165556) (lf 62125695688745) (lf 62125695688745)) (node (lf 16175079633) (lf 1022413882771505178) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 7010555462912068419604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819738705199775878) (lf 136348368306222) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307680279) (lf 119859250413626) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 16845832248) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 7010483408616565243930) (lf 8523800631) (lf 8523800631))) (node (node (lf 1288063580436119574) (lf 117656804573262) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 9224227824150620029082) (lf 126458870415456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709555343520) (lf 7674566187574735667212) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211529) (lf 1044957170078908448) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3408207) (lf 14899675192) (lf 581639)) (node (lf 12550774955) (lf 98961684070446) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1022398488803180558) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 101164599672846) (lf 909355) (lf 909355))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 3691405331) (lf 1080962874132250676) (lf 3691405331) (lf 3691405331)) (node (lf 981902380672499858) (lf 124805307924512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958563) (lf 936830092528189460) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 12214919222) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 1080966172667183162) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 12751495230) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164312) (lf 122056126201882) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476967587) (lf 1026938371710943318) (lf 11476967587) (lf 11476967587)) (node (lf 4228341815) (lf 123151745450062) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644005) (lf 103363488743436) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 101166076067876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3424599) (lf 118760007204926) (lf 1384583)) (node (lf 103915728511147) (lf 14630469678) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027415693) (lf 1022401787740766228) (lf 14027415693) (lf 14027415693)) (node (lf 2056395) (lf 936826793993306126) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 102266795671606) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400518164) (lf 16845668388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023651) (lf 6936696430122569564182) (lf 2023651) (lf 2023651))) (node (node (lf 14698111115) (lf 688133) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289750265880) (lf 9372062984415078187066) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331803290) (lf 1044959922079203408) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121530463204868280) (lf 91270202834976) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 99517413531813) (lf 1144037459715145824) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 981902372551442516) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 5903633721598635327502) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 96768163708966) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 101166881374256) (lf 548899)) (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 7010483402019495477262) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3391845) (lf 127557308317776) (lf 11476787339)) (node (lf 26941189316623) (lf 981902372551442478) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 855766399216762902) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 720657310414012436) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 102263507337262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 9150548930943806783542) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 138003608895536) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852433461) (lf 999903580947726358) (lf 7852433461) (lf 7852433461))) (node (node (lf 103364831641740) (lf 15436144742) (lf 103364831641740) (lf 103364831641740)) (node (lf 11584834534455803985946) (lf 125358687682646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287299617) (lf 5903597691702104670220) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678942) (lf 7305793446681575456800) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 846777891189915704) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 8412679162496524402732) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 8855464099248444571744) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 91268994875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3154255887) (lf 3457387) (lf 3154255887) (lf 3154255887)) (node (lf 11216124826914660876304) (lf 12080283700) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 124804905271322) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 828743701471100948) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963870385950048390) (lf 12080021509) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 131953878499386) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103971162662587912732344344) (lf 1022435875286089788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 96767358402586) (lf 17114800375) (lf 17114800375))) (node (node (lf 1318945) (lf 126452897726542) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 90169349013516) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 7010510435711887654948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3211601) (lf 107764756545596) (lf 1630343)) (node (lf 837764100167843978) (lf 12214255662) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638143177) (lf 1022413881966198798) (lf 15638143177) (lf 15638143177)) (node (lf 13355938164704931299370) (lf 846754801445732366) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1026919677798547508) (lf 12550840499) (lf 12550840499)) (node (lf 51132995625029) (lf 1022408385884373028) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 9932865556) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 1008906381149601846) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 8855401027962940342330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 124809469526084) (lf 1794139) (lf 1794139)) (node (lf 13872496542763149099064) (lf 127553684439066) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351717) (lf 1144031961552699399) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 1035945568885194830) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 118756651761676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 846766896073637924) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3211609) (lf 127556100358206) (lf 1384581)) (node (lf 97318390243469) (lf 16107044910) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513037) (lf 1022413882368851988) (lf 15906513037) (lf 15906513037)) (node (lf 1941613) (lf 122055320895502) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 12214452278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 1022421580158320678) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 7674566193072293806102) (lf 2056403) (lf 2056403))) (node (node (lf 981886983751221386) (lf 14362001413) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614297269) (lf 15033172046) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321755) (lf 124809066020952) (lf 6510321755) (lf 6510321755)) (node (lf 7852630109) (lf 96767761055776) (lf 7852630109) (lf 7852630109))) (node (node (lf 6641602578041397330052) (lf 1144046255204073479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 1035947767908483156) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 6936651389728249266190) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 828753597075750950) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 855780692398161968) (lf 1335429)) (node (lf 3825541159) (lf 136350985551916) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 9371981935014948159574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 999887087736193038) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 127557845188696) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1035947767908483118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412305) (lf 122055857823766) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 7674584206371291693076) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147957909) (lf 9060335662) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 9371927874227233570870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1022420481854636088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136355885383860) (lf 118757322850326) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 2214780943) (lf 16643981317) (lf 2214780943) (lf 2214780943)) (node (lf 105016045559979) (lf 139652339056726) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025179345) (lf 78074720927756) (lf 123710025179345) (lf 123710025179345)) (node (lf 9408965512754617893054) (lf 8560181050895361425440) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 565253) (lf 3195205) (lf 999903583229427768) (lf 565253)) (node (lf 15637815465) (lf 8412697176895033917484) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1022395190134030348) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 7969786151448175050766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131953275011240) (lf 125356405981236) (lf 131953275011240) (lf 131953275011240)) (node (lf 6107603027) (lf 1022408385615937568) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 7674692292762348781588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 98965106835508) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 963872580610670650) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 1130531062436134972) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 846761398515499034) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813465) (lf 123154362794068) (lf 15100813465) (lf 15100813465)) (node (lf 1423171021246464044) (lf 131956831289446) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1876069) (lf 96766418878476) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3342673) (lf 118759872987196) (lf 335889)) (node (lf 33538393350181) (lf 12482723886) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 1022435872199081998) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 7969849201842958352398) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 12282388643) (lf 9150548929844295155764) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076821) (lf 1022424878559035428) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 6789095455934860443670) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 12483338298) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 8412697184591615311930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558296054712582170) (lf 1022435875957178438) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 136905641238713) (lf 7969732118148251156512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414891845003001860) (lf 1035947770123173978) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 1080983764853276750) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 6124985643284297842702) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 108862657576996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1646737) (lf 3359067) (lf 108864805060676) (lf 1646737)) (node (lf 130304007577741) (lf 117653516173358) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963874826322060) (lf 1022425976996937748) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 893029) (lf 14899331086) (lf 893029) (lf 893029))) (node (node (lf 3422740499) (lf 98965106622469) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 123157516910646) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 124805710577702) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 14630821978) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 16643981390) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202833862875) (lf 15235481688) (lf 140202833862875) (lf 140202833862875)) (node (lf 208914994659388) (lf 7674674284960909033504) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 8412526040113757855876) (lf 1116987273641312300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 1035951066443415636) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 999881590177972238) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 103365233573926) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 108862791794726) (lf 155655)) (node (lf 88859811084653856798556166) (lf 102266124582956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953868501719538221060) (lf 1117018059967332436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454243913) (lf 7010456380421731205134) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 3539291) (lf 118760544075846) (lf 1138699)) (node (lf 8707655931444491223180) (lf 136347495546926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 15234924564) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 84672327663636) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 837764097616855084) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 999900282412793878) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684894349) (lf 15033491552) (lf 12684894349) (lf 12684894349)) (node (lf 1116994424628641944) (lf 15301640276) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139653010940122) (lf 2056284) (lf 139653010940122) (lf 139653010940122)) (node (lf 1720444884563640382) (lf 7010609512704666730528) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597575) (lf 3391803) (lf 118759067680816) (lf 1597575)) (node (lf 3825606697) (lf 1026915279751987244) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 8855446081551400173658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 8560027918612425900046) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206988890464952324) (lf 3211625) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 26941189365801) (lf 1080990361923141678) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473473078722576) (lf 16845553686) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114734831) (lf 6789149498030877360148) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546404981246148614) (lf 119852807602183) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 12482887738) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 138003608961080) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 127553416003606) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228079631) (lf 17046683655) (lf 4228079631) (lf 4228079631)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976446263456) (lf 6125039685380314759180) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 122056528855072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3211591) (lf 122058139467832) (lf 122887)) (node (lf 3959808043) (lf 9372026947921477763116) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 124809469067276) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 7969822180245194080270) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 98961684283444) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1022425977802244128) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 104463537258516) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825475609) (lf 837769595174993974) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841255) (lf 963872580610719802) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 104460249169982) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577650871) (lf 114359544709146) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885984291) (lf 981902375437156438) (lf 2885984291) (lf 2885984291)) (node (lf 103916332548268) (lf 139654620758136) (lf 103916332548268) (lf 103916332548268)) (node (lf 130307766132933) (lf 101164465455116) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 7674674287159932289060) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1106053) (lf 3490133) (lf 108864402407486) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 639022) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 15234875406) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 891790797719519246) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 9150611980239078457396) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 124809469263908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 84672461881366) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 1089614) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 8855464078357723643962) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 16845946950) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521802424) (lf 7231871362397781671968) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99517413499043) (lf 1035951068658057312) (lf 99517413499043) (lf 99517413499043)) (node (lf 17047216314) (lf 1144037459110920270) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563297027211302) (lf 666610816350584846) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 6936768496512700645414) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 6936804530807277813808) (lf 548875)) (node (lf 1035920284480454790) (lf 11543412780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369543875) (lf 1144046255204073556) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 6493974567954688507918) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3490145) (lf 118761215164496) (lf 9597722763)) (node (lf 26941189349415) (lf 125351037141038) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551566) (lf 1022408384944848918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 6936696429023057936404) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1026915281966759980) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1116992771199713334) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 1022435874480783408) (lf 122609976631447) (lf 122609976631447)) (node (lf 958517) (lf 846759199492243478) (lf 958517) (lf 958517))) (node (node (lf 103364831690900) (lf 15301927012) (lf 103364831690900) (lf 103364831690900)) (node (lf 33539064422427) (lf 17046683732) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555800657) (lf 2056414) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310388927) (lf 855771896305139744) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7010609525898806263864) (lf 1335443)) (node (lf 11879653543) (lf 981879282807242796) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 9371981937213971415130) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 7231871352502177021966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11611021453) (lf 3359083) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688721) (lf 102266661453876) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206673) (lf 1022420479841370138) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 96766955749396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963853893275631750) (lf 136347495284743) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1022421581634715708) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 720660608948895770) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580436119566) (lf 119855827861582) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 9224227824150619963546) (lf 131956428636256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859683) (lf 87970325725196) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 14899478560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3440975) (lf 127555697705016) (lf 1171591)) (node (lf 11611234443) (lf 981883680853491758) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1022399588314824718) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 7010609502809062080526) (lf 811083) (lf 811083))) (node (node (lf 5435957263) (lf 3539315) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 963869282075836468) (lf 3959840803) (lf 3959840803)) (node (lf 51133264076883) (lf 1044959918857977888) (lf 51133264076883) (lf 51133264076883)) (node (lf 958547) (lf 114359142055956) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 100064618463286) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322647) (lf 1116994970223018042) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117012018962432152) (lf 16845881406) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164280) (lf 1044919782925369370) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013838499) (lf 1026938369496236039) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 131948912214094) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 104463000387596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 7010609514903689986084) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3473751) (lf 122058542121022) (lf 1646727)) (node (lf 97318390292621) (lf 15033172014) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624713357) (lf 1022405086275698708) (lf 13624713357) (lf 13624713357)) (node (lf 2056363) (lf 114358739402766) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 837769591886659638) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1022413883576811558) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7010483406417541988374) (lf 2023635) (lf 2023635))) (node (node (lf 14698373275) (lf 1089620) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 688206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 15235416144) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089211) (lf 7010555469509138186272) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 1035953267681312868) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 1026938369496236116) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 6124994650483552600078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 6936804525309719674918) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7010609521500759752752) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 125355869110316) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 9371927891819419615318) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642281) (lf 7674566188674247294990) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3424613) (lf 122060286951512) (lf 13624270987)) (node (lf 34637904994319) (lf 1080981565829988398) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 1022425977131155478) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 87970862596116) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981044251920580612) (lf 376837) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6936804533563976614036) (lf 9371909859828724056118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 1044959919931719728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 104463671476246) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214813719) (lf 16107044869) (lf 2214813719) (lf 2214813719)) (node (lf 11584825526706189451290) (lf 126458199326806) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401323098192) (lf 6493893502061884063756) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1148555360443678910) (lf 882793494069411872) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 106501) (lf 3309885) (lf 8560136028093227171896) (lf 106501)) (node (lf 12416524453) (lf 8855401020266358947884) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9371972933313251541088) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063144) (lf 6936768483318561112078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 132503030833321) (lf 117659824472116) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898621072) (lf 1044959918455324698) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312604388730732592) (lf 8560117993903508357140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 136351925076026) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048106303450790821912) (lf 124807186972732) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 7010591495007622332442) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830169) (lf 139646433083399) (lf 6509830169) (lf 6509830169)) (node (lf 4094124085) (lf 131956697071716) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 7010555458514021908492) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 139271) (lf 3244369) (lf 108864268189756) (lf 139271)) (node (lf 1417261) (lf 100060793061422) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1022420479036063758) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 999902480899211278) (lf 1958125) (lf 1958125))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1080962874132299828) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 1022413883442593828) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 14899380244) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 1035927978913873974) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 9150548933142830039098) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278171) (lf 15235317828) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 6125057710773940551712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 55528894341157) (lf 1008926172358901850) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 1080981565829988430) (lf 4228309039) (lf 4228309039)) (node (lf 8707908163813707907236) (lf 9395994636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293463) (lf 8560136017098110894116) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646725) (lf 3227993) (lf 7674737355146901635140) (lf 1646725)) (node (lf 130304007577765) (lf 16643981358) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906414733) (lf 1022418280415428628) (lf 15906414733) (lf 15906414733)) (node (lf 7584194661) (lf 1044913185855602702) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 12214501430) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 1130507971215212582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 720658409925640214) (lf 2056371) (lf 2056371))) (node (node (lf 10805797013) (lf 14362386518) (lf 10805797013) (lf 10805797013)) (node (lf 136901614297257) (lf 15301640270) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241869909) (lf 124809469689944) (lf 6241869909) (lf 6241869909)) (node (lf 7315628093) (lf 6936804522011184791584) (lf 7315628093) (lf 7315628093))) (node (node (lf 8412490009117514285188) (lf 1144050653250650119) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 1080983764853276756) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 7010438366023221690382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 8560118003799113007142) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 104465416306736) (lf 1597573)) (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 9372026971011221946454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 87970459942926) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3424615) (lf 1818716) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1080983764853276718) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 124809469149206) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 738671708923527188) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 8926167086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 8855473083357955145782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1022435875017654328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 122055857766422) (lf 2023543) (lf 2023543))) (node (node (lf 4228128791) (lf 16644087928) (lf 4228128791) (lf 4228128791)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025179297) (lf 5903624713299868942348) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 108862389141536) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3227973) (lf 104465953177656) (lf 1155205)) (node (lf 15637881001) (lf 9371927868729675431980) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 1022413881831981068) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052578913616040) (lf 792711605917188110) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 79174434898054) (lf 3457393) (lf 79174434898054) (lf 79174434898054)) (node (lf 131953275011216) (lf 126455917625396) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107619411) (lf 1022413883174158368) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587536) (lf 7969840197942238478356) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972893719) (lf 98961684070407) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 1008908577555464250) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930391) (lf 12617277500) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 103364428267546) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813457) (lf 125353251864660) (lf 15100813457) (lf 15100813457)) (node (lf 103916399665325) (lf 136354877866086) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 7231952416195958210572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 792723700545093668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3375445) (lf 122058407903292) (lf 598033)) (node (lf 26941055082509) (lf 102259816349742) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 124804099964942) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941675) (lf 855762000700489742) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 12282388627) (lf 8265123228703135580212) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1022425978070679588) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 6936669408524805292054) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139161) (lf 12483354682) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 12765561280206010400794) (lf 124807858061382) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905641107641) (lf 738678305993293856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274414894044026257412) (lf 1144034160575987719) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866551) (lf 1144034160575987790) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029942616103) (lf 6493920524759159963662) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490079) (lf 114360215797796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384601) (lf 3391835) (lf 118760409858116) (lf 1384601)) (node (lf 103915460010125) (lf 119852807864366) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756332376204) (lf 1022435872601735188) (lf 129756332376204) (lf 129756332376204)) (node (lf 7315693613) (lf 127552879132686) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 100064618266629) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 125356540198966) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 124809469280294) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 7010555464011580047382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684845205) (lf 14630469639) (lf 12684845205) (lf 12684845205)) (node (lf 833265998702641304) (lf 17046683726) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202833862871) (lf 16846094424) (lf 140202833862871) (lf 140202833862871)) (node (lf 208914457788476) (lf 828750298540867616) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1080987063388209236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 82472901722126) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440943) (lf 7231979452087373643814) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548871) (lf 3211569) (lf 114360350015526) (lf 548871)) (node (lf 88859811120682653817520134) (lf 7896044227642150830124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940559313576148996) (lf 1080990361923141716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 693632414114856974) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1006739467) (lf 3318163) (lf 13288308806) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 139646433083438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 43435743043599) (lf 16845537300) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941733) (lf 6051252713483388846100) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 11543085061) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 100061195911222) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1022424879364341808) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 101165136543766) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684796045) (lf 15301640197) (lf 12684796045) (lf 12684796045)) (node (lf 1116994424494424216) (lf 15435874388) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139653010940118) (lf 127558584352872) (lf 139653010940118) (lf 139653010940118)) (node (lf 210015244697662) (lf 846764697050382368) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1204363) (lf 3440955) (lf 11811913776) (lf 1204363)) (node (lf 7046832169) (lf 1035922479140945964) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575462789254) (lf 8855464095949909688410) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 90169483231246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11610988683) (lf 3228009) (lf 11610988683) (lf 11610988683)) (node (lf 26941189365777) (lf 1117019159478976558) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 1022405086678351898) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 7010510426915794632724) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782161559) (lf 123154362794030) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930775) (lf 12482936890) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1044959920468590648) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 6789122479731647971354) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228046863) (lf 17046757502) (lf 4228046863) (lf 4228046863)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062240) (lf 6493974566855176880140) (lf 123709958062240) (lf 123709958062240)) (node (lf 3383707) (lf 1044923081460252704) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3162443) (lf 1044936275599786040) (lf 188423)) (node (lf 3959775267) (lf 12080021550) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 1044959917515800588) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 828740402936217614) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1008905279020580916) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022431475360464928) (lf 14698569923) (lf 14698569923)) (node (lf 1085497268139327664) (lf 107762072190996) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 12214255621) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841239) (lf 981886979388637242) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570696) (lf 138003609010238) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 972862188082102298) (lf 2039929) (lf 2039929))) (node (node (lf 3422855203) (lf 981902375571374166) (lf 3422855203) (lf 3422855203)) (node (lf 1564735) (lf 117653516222542) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 7010609501709550452748) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 828752497564123172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187975) (lf 3359063) (lf 114361960628286) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 688174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 16845488142) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 999907978457432078) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579221) (lf 9150620987438333214772) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974708232082422267924) (lf 1044959919126413348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 638983) (lf 14698111123) (lf 14698111123)) (node (lf 11511025036863824265240) (lf 9150666026733141884986) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331868874) (lf 1022435876628267088) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9187586568371679461560) (lf 7674593220167616217120) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125905692565667) (lf 1080987063388209159) (lf 125905692565667) (lf 125905692565667)) (node (lf 17047216310) (lf 1144040757645852750) (lf 17047216310) (lf 17047216310)) (node (lf 131407277777095) (lf 81373390077966) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 792724800056721446) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 828759094633889840) (lf 286739)) (node (lf 8486322021408760414342) (lf 117659287601196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369576645) (lf 8412697199984778100822) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 6789122473134578204686) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3514795) (lf 13959397456) (lf 10403029131)) (node (lf 26941189349391) (lf 126450682986542) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758518798) (lf 1022413882503069718) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 7231844334202947633172) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 100064484048942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 1144014369366589494) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 124806381666352) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564565) (lf 103364159832086) (lf 7852564565) (lf 7852564565))) (node (node (lf 103364831690892) (lf 15435874309) (lf 103364831690892) (lf 103364831690892)) (node (lf 11584834534455804051498) (lf 119861129461846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332555800609) (lf 15571116136) (lf 53332555800609) (lf 53332555800609)) (node (lf 140204310257855) (lf 999903581618815008) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597587) (lf 3195197) (lf 7674692312553558081592) (lf 1597587)) (node (lf 12416524455) (lf 1008900880974118956) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 9150666044325327929434) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 747675609643401230) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187981) (lf 3391851) (lf 1187981) (lf 1187981)) (node (lf 11215841098488869093392) (lf 837768491972378676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 1022431474957811738) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 7010591491709087449108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7896026202252887867526) (lf 136348502523950) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 125356808634426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 1022425979681292348) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 999887088541499418) (lf 7986798647) (lf 7986798647))) (node (node (lf 1288063580436086798) (lf 123154362794062) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 9224218816401005428890) (lf 136354475212896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 7010501415318493364236) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 127554087092256) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3457359) (lf 999903583497863228) (lf 1237127)) (node (lf 12550758563) (lf 1008905279020367918) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1022405085873045518) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 7674692289463813898254) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 981883680853753908) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369477) (lf 15235022880) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 118757188632596) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 963870384875814966) (lf 12416393367) (lf 12416393367)) (node (lf 135801968320663) (lf 8043744288718243676218) (lf 135801968320663) (lf 135801968320663)) (node (lf 9150593986187843141784) (lf 1022425980218163268) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 10335518746) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476983971) (lf 1026938371845161046) (lf 11476983971) (lf 11476983971)) (node (lf 4228341807) (lf 981902372551442510) (lf 4228341807) (lf 4228341807)) (node (lf 134705543946405) (lf 108861046964236) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211543) (lf 7674692301558441803812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3490135) (lf 12751437886) (lf 1187973)) (node (lf 103915460059301) (lf 15301640238) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513093) (lf 1022407285298987028) (lf 15906513093) (lf 15906513093)) (node (lf 1663147) (lf 972855591012335630) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 9150422830154240180278) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1022418281623388198) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 7231844335302459260950) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 688135) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974313) (lf 14362001486) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956382669815962) (lf 16846028880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 7674638256163890004000) (lf 2056411) (lf 2056411))) (node (node (lf 125906229469349) (lf 1117018059967332359) (lf 125906229469349) (lf 125906229469349)) (node (lf 5033730115) (lf 1008926169741606996) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 6493929531958414721038) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 7010591501604692099110) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 7969840213335401267248) (lf 1138821)) (node (lf 2751782949) (lf 126455380754476) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 8855473100950141190230) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 7969714093854136991758) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3457381) (lf 14496268376) (lf 11476885643)) (node (lf 34637770711055) (lf 1117010363385823278) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 1022431474689376278) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 7010501419716539875348) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981059645284720644) (lf 1089582) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 8855419040162426601526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 15235153968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 107762206408726) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214813711) (lf 16107217008) (lf 2214813711) (lf 2214813711)) (node (lf 11584834533905444192282) (lf 131955757547606) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401323098144) (lf 7674485122781442850828) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1148555360443547838) (lf 8560172043696106668064) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 172037) (lf 3350935) (lf 103366441533496) (lf 172037)) (node (lf 15637749925) (lf 9371909854331165917228) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 9372026976508780085344) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 7010555459613533536270) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3154239499) (lf 3375473) (lf 3154239499) (lf 3154239499)) (node (lf 132503030833297) (lf 119858847760436) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 15234973722) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 101165002326036) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 12080021511) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 139650460008506) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048137830297584074776) (lf 124809469460540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 828747000005984282) (lf 16712130775) (lf 16712130775))) (node (node (lf 6509830161) (lf 139647037456462) (lf 6509830161) (lf 6509830161)) (node (lf 4094124077) (lf 136354743648356) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 7674638245168773726220) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 6936768495413189017636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335879) (lf 3260753) (lf 8560226102284798001212) (lf 335879)) (node (lf 26941055131685) (lf 981884780365135918) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 1022425976594284558) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 103363622961166) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1116991671688134708) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076869) (lf 1022418281489170468) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 127553281785876) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 1144014369970962486) (lf 14563877013) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 9371909862027747311674) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558296054712647754) (lf 16845930564) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 136905775325369) (lf 6789140497428692369440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88253503491431971867082756) (lf 1026940570734198874) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 1144031961552699470) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 14899314700) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359007) (lf 103365099356196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253521) (lf 3277145) (lf 891820484533469252) (lf 1253521)) (node (lf 103915728511117) (lf 17046683694) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756332376260) (lf 1022420479438716948) (lf 129756332376260) (lf 129756332376260)) (node (lf 925805) (lf 9530212366) (lf 925805) (lf 925805))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 117659958689846) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419007622332438) (lf 1022425978204897318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 999887088273063958) (lf 1859795) (lf 1859795))) (node (node (lf 10805797005) (lf 14362402902) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297241) (lf 15435874382) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321749) (lf 1044959922616074328) (lf 6510321749) (lf 6510321749)) (node (lf 208914994790492) (lf 7010591498306157215776) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 8412526037914533249156) (lf 11543101484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 1117012562409111636) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 7305586271203111387150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522861) (lf 101166210285606) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 107763951239216) (lf 1138823)) (node (lf 3288670245) (lf 94563637772332) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 9372062999808240975958) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 6125057700878335901710) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 15570108508) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 1026943867054456878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632502259728) (lf 138003608682518) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735087) (lf 8560027921910960783380) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 117656804573230) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9150620988537844842550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 101161714286648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 10067083286) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228128783) (lf 16644104312) (lf 4228128783) (lf 4228128783)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025113761) (lf 6051198665889813790732) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 114359947362336) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3260741) (lf 108863999754296) (lf 1220741)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1022420478901846028) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 999895883829346318) (lf 909421) (lf 909421))) (node (node (lf 79174434898054) (lf 3482023) (lf 79174434898054) (lf 79174434898054)) (node (lf 131953274978448) (lf 131953475846196) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107586579) (lf 1022418281220735008) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587504) (lf 846758099980615700) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 98965106884660) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 1026922976333381690) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 15235252284) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783927) (lf 855768597770256410) (lf 17114783927) (lf 17114783927))) (node (node (lf 123156108083344) (lf 125351037140999) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685107381) (lf 139653412798566) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 7305739392490930634764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335897) (lf 3391829) (lf 12617220156) (lf 335897)) (node (lf 33538393350157) (lf 1026922976333217838) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 124809469083662) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 999903580410855438) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 8855419039062914973748) (lf 12550824099) (lf 12550824099)) (node (lf 51132995510293) (lf 1022431475628900388) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 7010456384819777716246) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 102263507550266) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 9150566947541339553850) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558295504352788506) (lf 124809469542470) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136904835801273) (lf 8560027928508030550048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414894044227608580) (lf 1026943867054456839) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819316918) (lf 1026943867054456910) (lf 12819316918) (lf 12819316918)) (node (lf 57731273252903) (lf 7010429358823966933006) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522847) (lf 11006607396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646745) (lf 3440987) (lf 13154091076) (lf 1646745)) (node (lf 130304812884133) (lf 123151745400878) (lf 130304812884133) (lf 130304812884133)) (node (lf 129755929673868) (lf 124804502618132) (lf 129755929673868) (lf 129755929673868)) (node (lf 892973) (lf 5903633724897170210836) (lf 892973) (lf 892973))) (node (node (lf 10403094675) (lf 1105925) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 126456051843126) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 138003608813606) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 999895884366217238) (lf 2007157) (lf 2007157))) (node (node (lf 12684845197) (lf 14630838362) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424628740264) (lf 14362001492) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 140202699612375) (lf 127558583386204) (lf 140202699612375) (lf 140202699612375)) (node (lf 1711431637323710524) (lf 999900283083882528) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 56628003282983) (lf 810742496161595436) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 1117015860944044116) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 5903651735997144842254) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 855775194840023078) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155659) (lf 3244337) (lf 11140825126) (lf 155659)) (node (lf 127005875298467) (lf 8412553061706957799468) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115941660810297348) (lf 1117019159478976596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 84671925010446) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812045835) (lf 3375457) (lf 14899789894) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 119852807913518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 1022405086409916438) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 6125039689778361270292) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 11543814188) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 963870381587415094) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1022425978875985968) (lf 135804250415255) (lf 135804250415255)) (node (lf 958565) (lf 7010609507207108591638) (lf 958565) (lf 958565))) (node (node (lf 846764701211852940) (lf 15301910628) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1531963) (lf 16107044948) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 1818723) (lf 139652943790294) (lf 139652943790294)) (node (lf 210015244632126) (lf 999902482107170848) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1335435) (lf 3473723) (lf 14899609648) (lf 1335435)) (node (lf 7046897705) (lf 1080958476085739564) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575395639430) (lf 8855473103149164445786) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 6936723447322287325198) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155211) (lf 3260777) (lf 1155211) (lf 1155211)) (node (lf 62125695688749) (lf 1144046255204073518) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 1022407285701640218) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 6936768486617095995412) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 126452897726510) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 15235219512) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 6936696432321592819738) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551816850932691550222) (lf 9060384846) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 9224227824150620029098) (lf 125359358771296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709957996704) (lf 6789122472035066576908) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178761) (lf 10738171936) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3359055) (lf 12348784696) (lf 319495)) (node (lf 11611234467) (lf 98961281417262) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 16845471756) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 999900281875922958) (lf 909387) (lf 909387))) (node (node (lf 2214731791) (lf 3473779) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 1035926877187457076) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1022435873407041568) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 108861583835156) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 12214902838) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 1008908577555513402) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 1044959920871243838) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 118757591285786) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 119852807913550) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644037) (lf 7969840193544191967244) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293461) (lf 8560118002699601379364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253511) (lf 3408215) (lf 999917877283455038) (lf 1253511)) (node (lf 97318390292645) (lf 14362001454) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415749) (lf 1022399588717477908) (lf 14027415749) (lf 14027415749)) (node (lf 1859755) (lf 108861181181966) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 9150666023434607001652) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 15235055652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056439) (lf 6789122477532624715798) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1105998) (lf 12550627467) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 9372026955618059157562) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126021967331868826) (lf 124808529150032) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1121531562716496056) (lf 8560036935707285307424) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 125906229436579) (lf 1080987064931844192) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044470) (lf 1144046255204073550) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407277777063) (lf 5682272792713718054926) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 8560081975002093977638) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 8560118009296671146032) (lf 548883)) (node (lf 1035927981128999046) (lf 119858310889516) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026930679425286276) (lf 8486484176279750525014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 6936696425724523053070) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3375461) (lf 14899871824) (lf 10403045515)) (node (lf 34637904994343) (lf 136347495596078) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 1022420479572934678) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 7674566191972782178324) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 100064618266670) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 1080963973643927606) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976533143) (lf 124809469362224) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 855766398747000854) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364428988556) (lf 15436128358) (lf 103364428988556) (lf 103364428988556)) (node (lf 11584834534455804051482) (lf 123159664394326) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555735073) (lf 16846225512) (lf 53332555735073) (lf 53332555735073)) (node (lf 140203773386943) (lf 104464342564896) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3244349) (lf 7969840217733447778360) (lf 1597603)) (node (lf 15637749927) (lf 1116987273641623596) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9372026973210245202010) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 999890386271125518) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1417357) (lf 3441003) (lf 1417357) (lf 1417357)) (node (lf 11216124826914795094032) (lf 12080234548) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 1022435873004388378) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225344864161882050265136) (lf 7674674278363839266836) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963870386017198214) (lf 837768495663366196) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 126456320278586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 1130512370738184252) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986667575) (lf 87971265249306) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288063580033433614) (lf 125353386082382) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 9224227823600260169882) (lf 139653010145376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 7969732107153134878732) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 6789149506826970382372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3490127) (lf 104466221613116) (lf 1368199)) (node (lf 12550758539) (lf 1080962874132037678) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 1022407284896333838) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 7969840194643703595022) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 1008905279020630068) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 16845635616) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 122055723548692) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 981884783385329718) (lf 14563877015) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 8412679170193105797178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454455960) (lf 124807723843652) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543862660726840) (lf 14899429402) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 1026938369496236110) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 114358605185036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 7969840206738331500580) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3539287) (lf 14899724350) (lf 1253509)) (node (lf 103915728511141) (lf 15435874350) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027366541) (lf 1022408384810631188) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023323630321834) (lf 118756785979406) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 9371783759039157452854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 1130506871703568422) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868939) (lf 1106004) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717107974297) (lf 14630469710) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555817045) (lf 118753900331096) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056379) (lf 999895885037305888) (lf 2056379) (lf 2056379))) (node (node (lf 125906229502117) (lf 1144040757645852679) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 1026940568519524436) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 6789077437138304417806) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 7231952430489609371686) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 103365904662576) (lf 1204357)) (node (lf 3288670247) (lf 131952938975276) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 9150621006130030886998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 720654011879129102) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624369291) (lf 3359079) (lf 14899937368) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 1008926169741606958) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 124804636835862) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 7231862348601457147924) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147925139) (lf 1105966) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 9150566945342316298294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 16845766704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 114359276273686) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128795) (lf 16107233392) (lf 4228128795) (lf 4228128795)) (node (lf 105016045559987) (lf 136353804124246) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401323032608) (lf 7969633027961332547596) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1148555359906676926) (lf 107762877497376) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 303109) (lf 3547567) (lf 7674701319752812838968) (lf 303109)) (node (lf 12416589993) (lf 8265123224305089069100) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9372063005305799114848) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 7674638246268285353998) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301985295) (lf 3408241) (lf 5301985295) (lf 5301985295)) (node (lf 97318323159184) (lf 123157382692916) (lf 97318323159184) (lf 97318323159184)) (node (lf 5839167571) (lf 1022407286104293408) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 7010609506107596963860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 12080701492) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 102260219166778) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048137830297449857048) (lf 1044959920737026108) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130743) (lf 101165404979226) (lf 16712130743) (lf 16712130743))) (node (node (lf 1297089471455625232) (lf 119855827861588) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094074925) (lf 139653278580836) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 7969786150348663422988) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 7010555471708161441828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3293521) (lf 114361826410556) (lf 204817)) (node (lf 26941055131661) (lf 1008906378532012078) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 1022431474152505358) (lf 5302214667) (lf 5302214667)) (node (lf 2056429) (lf 7305766415188206534670) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8855401024664405458996) (lf 12550856883) (lf 12550856883)) (node (lf 64327672078421) (lf 1022420480512458788) (lf 64327672078421) (lf 64327672078421)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 12482723845) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 8265123232001670463546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558296054712647706) (lf 1022431477910601798) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 136905641238745) (lf 6936714450018637217824) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274378863047984037892) (lf 1026940570868416602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 1008926169741606990) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 127552744914956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 7969849213937586257956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384593) (lf 3342681) (lf 8560181070686570725444) (lf 1384593)) (node (lf 130304812916909) (lf 5637783598) (lf 130304812916909) (lf 130304812916909)) (node (lf 114362766885004) (lf 855765299705135124) (lf 114362766885004) (lf 114362766885004)) (node (lf 7584194605) (lf 1044957168870948878) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 119858981978166) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 1022435873809694758) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 87970996813846) (lf 1859763) (lf 1859763))) (node (node (lf 12684894363) (lf 14630469637) (lf 12684894363) (lf 12684894363)) (node (lf 136901614280873) (lf 16107044942) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025195735) (lf 14496325720) (lf 123710025195735) (lf 123710025195735)) (node (lf 208914994790460) (lf 7231952427191074488352) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 8412526040113556504708) (lf 963864884029014060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 1026943867054456916) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 675618015605342222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 7010609516003201613862) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 108863462883376) (lf 1204359)) (node (lf 3825541157) (lf 963864884029276204) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 8412724223781565628506) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404873) (lf 7305649321597894688782) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206973497100812292) (lf 3506535) (lf 15571075176) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 1035951066443415598) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226540187664) (lf 1044959918186889238) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449731119) (lf 90169885884436) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838659603) (lf 119852807602181) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 124806918537272) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1044957169407819798) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127759) (lf 17046683653) (lf 1812127759) (lf 1812127759)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 81373255860236) (lf 123709622460577) (lf 123709622460577)) (node (lf 3482023) (lf 972865486616985632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 3342661) (lf 114361557975096) (lf 1351813)) (node (lf 3154485291) (lf 8855464070661142249516) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 96766553096206) (lf 893027) (lf 893027))) (node (node (lf 9664848006) (lf 3539313) (lf 9664848006) (lf 9664848006)) (node (lf 1080961228892078224) (lf 136351522422836) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698602707) (lf 1022420480244023328) (lf 14698602707) (lf 14698602707)) (node (lf 8892402629997261095088) (lf 8560136008302017871892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 1026919677798285319) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669479) (lf 1080966172667134010) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043033) (lf 16845865020) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 999903581216161818) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 136347495596039) (lf 1335331) (lf 1335331)) (node (lf 12685107373) (lf 136355548954736) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 7969822179145682452492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 6936804524210208047140) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3424597) (lf 14899707964) (lf 598057)) (node (lf 59926672416781) (lf 1080966172666970158) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794251) (lf 138003608616974) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 104463134605326) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 3391869) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 8855446060660679245876) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 1022435873675477028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 693636812161368086) (lf 2056437) (lf 2056437))) (node (node (lf 3959644179) (lf 1026922978548154426) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136297) (lf 8855446063959214129210) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245066955) (lf 1044959921408114758) (lf 122610245066955) (lf 122610245066955)) (node (lf 1121531563521933528) (lf 90170691190816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517145063587) (lf 1026943869403299936) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650796044470) (lf 1035951066443415630) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798918) (lf 7674512145478718750734) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 14899511332) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646761) (lf 3473755) (lf 14899773508) (lf 1646761)) (node (lf 6936768500368374268044) (lf 126450682937390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332327052) (lf 124809469132820) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177957) (lf 6789077440436839301140) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 94566925844524) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1044959919260631078) (lf 135804653084887) (lf 135804653084887)) (node (lf 991349) (lf 96767089967126) (lf 991349) (lf 991349))) (node (node (lf 10805747853) (lf 15033171973) (lf 10805747853) (lf 10805747853)) (node (lf 1116994424628740248) (lf 14630469716) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1144037465621479638) (lf 811100) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089087) (lf 8560118000500578123808) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 7896017206044386557996) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021443) (lf 1035953265466703956) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498665) (lf 6789095451536813932558) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506479) (lf 999903582021468198) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p37371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9bc6238ce90066088490b86171146236c3f281d7038234044c39118a42f10c421b8d631aaa01440208080a42b08dc15b52138ed61dbc1f047e7919a1f9a905c6ef0cbe1dbc36f862324161af42e8826f0785484606f8080a41f056c040520d8cfa284a905c6ef0dce1c54311876106021742904c241076a0e42903d0af0e1219043ba5205872220ac2ae5203897e0fdc20f520186b20d44081814d025547fe8e7856b0cde131c262824b23fb091c01851fb81d206f403e84b2a16b0efc85a51f982ee3e2a8fbc2df05ba4632415c82b106e220a8fac76b0e721a943c951f3879646828e6c72f239947c607381bca37746ec3c9486991aa21a2427c88d109d47be0ad823723db03ac04051eb906e20aa8f4c81523cf22f444e5161879645828f2c2c707920e328f1c8eb10421e0c8f0c6d30719477e4448594a3bb437446e51db897615528ecc1610ab1475e8c3866ea3ab2384444484791da211a8e9c7250d2a1e028e8c0dd0179473e33286f50ad547360908330a39710542ef5189911646228e4c2370709471e2258080a31f12442fc86baa14f1dbc85283ad214e0b7416f918ea38b451c03050a58ede19b4126824f2149470e3f0881b919a206a40fc885103d470625d84f0a37f17ac31b51bd8d021aea43cc68f10f146ee37683a6a3731a3c3c051b7916219428dac6a30f2146ce39d8790a35f1dbc8d78566a3631dbc0b585690ace19b48d7c6f9075d46b63848ad48f3b1e7446f47a58f4a23743bb4879911621e48c45199a33221a28d4c689235146ae12483bf235302bc142487990f21e043d286c711ba1dd28d3c8ed10f146262ac85570c8e46228d2c69b0f0d468e3518796a3431ca43c2488b91d623bc3d2879d11ba21ec8d047a18f42222a8a4c06122920daa8d0c5590aae19048cfc6cb0ee9467608181308a93148427845458a8a01f42a442bb84720ada15cc2bb00ee0ae228dc74306b1145628d86eb0a29466e34e872907aa1e0a8ccc8d511e1178e2d785e2a32f16cc2db820a91571e94455865091031e844405195a3261dd4866c8dd0f4a21e447590cca327115434d86c70d961e0486c8554a323238443d518f88ca118c018518d88c2117401850d9a1b221ea8c5c09707f2042c01851898da21e028c3c5b50b6e00c28c2c7270f01460e356918191be238445b517fa15222d28bec67722da45ee35687f711da22d28bcc6891eb945de2d886871eb945d60578282a2e7455c4754801816e38fa3cfc5af1046209c3ce879f0ff22264458829f0bc6121432847a38f4620028b8c5e10ff645be46a889aa2db08fc1538298a2d70efc1d3437f86fe19428b4c89d117a21aa8b3c0e3057945963c491530531458e0578286a2c30b1c1c6428d8c86193c358828d0915457e24b829f0c9e122a8aec243058e0e528adc4b709dd456643c915791da23723fec8bd0ff9455612183cf053e1e248a9c7fd117a23ca8a8c0c1017e009403a812aa29f03ec08d514d86d2452e0309149903a451e45987aca28b0b6c37d810706a5450e1f784208bcf013c2f3820aa28300fc11481c703e90c7619c837a86270c4c372831ca27f013c1158208a27b12fc2b3513b820203fc37d513985a20e9a89bc1290e8604aa89ac2cf06a538560a181471c2944ce37686f90a2544c627b84ff0df544be0858561099144b601e8153010114362f584450a1944ae2d985ed0cdd44a60e381f2a24f08d431b512180a24482892c3b52175448e7ae866f0eda05c27ccc22b04520a027cac6850d0218d27c8cf911f3210ac7ca4f91886210dc7c8512187ea107a88fc3a5039a094288ed0a1084a446e21f844108e93d763b782490cdd3d4e7a98f67042a3d727a9c21b04423d4a286c04f0a194466027822d0101445e11183649d1705e40be8e8aa22b158c337511388be19ba87fd0ff0559444646d88048a1b083401784228a13143428486faa21f014422280809f5b3eb43548f9ca21b09d415f510b8b661dac39c86faa2130e0c1bd87150635441e0b9817706354416180837aa2071a24140510182fe060c18d50ff900a43f646d87e4a1ef08a487b50fb86f2188c55c50f982ae06f287bc04f038e083287ac04f0456083a420c8d9108143ce2528080a1e343bc2ac838f10f21b343d288dd0ef943be41088290f4a1e8446e88810aae156436586410ef943b61e680b7035543ae39483d70f1143a62278080a1cf43943be88dd0f4a2084460838d0c9a1b6a872c63f0c861b6c1c690e3918a235441250e180ea151a86fc4b70a4213ba86ec8ed1041436e8618782a1b31e7447750a3a14615b286bc2d1063543562908592a1a716c42e750d18e861bea867c76d08be15aa866c69b08aa1e043688554a19711243af50c982c20e52863c40b006142fe385867d076e1dda85dd0bf0f4a237485d88230f3a23bc862c7850f0e1b1c31e8776a1770e3c36690baa18723bc860c8e1104542fe41088eb071e1b4c3c250bd858a0e3285dc3910c861dda85cc87910f61e943ce88dd11de42de3ba863d0f0142d612483aaa167058412185570db20e52858c2d707c922b634e823f0f061944477837f91c222b21bec37f00f60df2857c4b90ae61552856c3ef087e1c4c20750ab82c20e42854c8ed11d5429e2b586f9075942962b590a3898a131c01850a187ea109a319c73d0f3118c6318807f0c65) (ReplayFast.packedGroup 6 0xf1c1c64873807600fc4394e1d807a00fc6bdc2d1077a0c6a3f8c263112623543f84d6d8cc61b026b1c7fd104d355621c8ce89a97438c36d4d29807a00fc1678d289a8b1a6439681ff22e20a723fbc8ed0fed34a61b883189a23074c66b4d01842a33fa674cd1100c1333e70e8e230bba387a651c0611a22028a439c24910e532760368071056d32163518792988f00fc0208faf1fe616ec7f7494f8d4217ca44ac5b11129226e44d88d51095228e16b8350912b1c4c31185ce90e70efc14341bf837e00ec020866908f91eae45e88948dcf345c674825b188d197e1eb8ae8894323343d58060865712840ebd21700c106fe64e86df0dce48a4451862f0cbe0cac36081d7129e351430e85f90b721bcc35387451ada333c439875d1a96020429f814f02aa32146aa8d63085a48ec01a8ca3008a34a40a18d6d01aa197c3608d7b04a6340401781bf081e48fc674821f05d6487e030921f03a948fe334827108f148ee38386790b5a0c6418b81d1076216fc3bb9239912623544714d7b8ede35ea6aacc85006a0354211802f07de35542198d009af70f0c4878d3e9a03328c0228d290286082c6808327043245326a5c0dd18ca1dac3b7819d07c6352a439cd6d0dbe1b9c6a28ccf01aa1d146bd8439028a16442508853119a21cc29a84eb0eda1dac2c38d8a993b1b7c3739229114618bc32f832b0d82075c4a78d450c3a1a9c3a28d6d199e035491c87631af605142c8923f084a48ec06e8081029a0dd464e523f9ada35ec21c84eb0a6a21cc4668853094548f60a68080a47348e429f808101ba48ec27e8d8aa4731db43b58425247603740408d8b0a8615fa6a2ccf312aa1d8a3e5c8d90f9532763b6876b0ede161c1f08c9d033635124e6c543010125560ab89cc929f19e430e85f90b5a012c028894f0eba255491d92389187238446186daa47735b46b1848318c948e6378804d00a21b9c28c89a91af613b46b14955809a328a4a7c04f009a1db43b586f30dce1b7c3b18355129e328c4aa83271a5125560278d00929f147c4aa894f12a6252c34a92390a76253425d84151b1d48e64aa89510ae24652195c8a3245212b4195490f921e280c1d989fa921f0ed41db8aaa86571b9c36f890f0ec61ae430e862f1a2e48e4040814d06ea0cac65147ad8f5a018287dd0fb0f9d0cae3b5876f041e0f7c6808d4b06560a3c52852399af6345c37886e7009a012c0278051194631946808d630a320a44276891ca45f488c089911190e21f0646d87c08f671ecc88882b0a44710d429b4d2380c20274688cd2f0f5133f643988cd18bf1f840db490f895a1d7435c862f24461664917804d193a012c62f8cfd009a1b9c379804f06aa348c4878d1099fb013c67e523788024532911d2230096013c02686e70de60d546948d1719463194680890f864e0a4448752238eda1dac9115235973615cc5c05223810214fc9115233829e04a2918c81b100d48be2a1922d89620202409c8d5102548ae25686c0918b235446286daa443233443947bd91b21ef287dc8cd0fc1363e39584ef22d2177a69cc8511a5f236c3d94cf382b2273607380809147075c914865f0d7a1aec451803f0082363c67485bb1aa924061da83b31201228e07586df0dce1d844e6865f0dde1b9c88c85f3046e02044c8876b134a1c9434a876f12b6245c1e7824311460dc449b83b3058a33be86d838c91471dac4d2876f12b6245c1e783df129207fc67941d7a4521bbc373865f0ede1b7c0eb88a321f6188c35e86bb0b9e1d842e8823701d60104040911900a217cc4ad899119de0ed41d9890903de24da677cd3919de177469750fba452197c87d9221046e18bc35e52298dce197c36f862d0d76489e226875ea443228c0eb92290ede34fc91082b5244d48a645181d70cd6197c3b786c11a7e48840728285244f2cb41da8a12a443261c4c58080a41703a404050fb9146075c37386df0ec218bc3168d3f24160ecc87d520b8ede2cb287dc6f30dbe2ae418b803d0cd60ed44c58a1301020ad405582849147075c37986e70ede1b7c4e686231a7e228c3b18d2902aa0c5c64282e91571228e31188a2939b1b9c36f875f02b61d82451d0fb07662cb20ebc6e70dbe075c3b189cd1146056466748a3939a1b7c37381d70ec218b4317920b199e488432f86c11ada228c0738081221e012c6b18c65090626ba4e6c6df0dce075c3b0861d0c5a18bc3b1920b0eda197c914922b0d8235b44e6853b244d2736451922d0102443c4f589cd1ac610544d7522d81c64872915c62d0c5e48866c1876d24421db42b984ad13ad48a636f86e703ae1d8c2a1853f245148869108bef8ae22fba914c76d0ed6488a913cd830b1e307c2b98bf6a44715fc6c549d793ae2754040521fa1fa1ea20ebc1d70eba35ec905865f243e1b049118ccf244e360c9148571244148a63b68beea44f360c26c81811909488e32f86c11af61db49118d830b1a15cc2548c1e8f5b1eb408988b30f89489629b914780c2451c43a52238cbe1b046bd8d830b1a48862548bf6a43f075c3ae8d7b24161ae490f8183030a360c66785a9190a163426c8bf6a43f075c35c921d8cd211ea90dc0610946485e90b87aaa43321cc90bc8cd10a5228e33487e5808200ec23c41d7a4161b9c32f86df0d4e1d1435e86bb0ebe08dc075844d02b6363c90a825304ea)) (q (ReplayFast.packedGroup 6 0xcc050409d8066027204fc033013d028e01980a28247011409140b9808602e2101c0470405081602382048403011c1004115806a0452204c0390811077601b81dc822700d408944198092106220dc0490835105e02484168bc316bc2f0485d91c22172448c8e111211ec647687b0912f23b444b486591da21923eac8ed0fa920f6459883c8fd322cc3f447b791661eda446c8b3114d21564598854907723344524837919a20ea3e7c8cd0f9d1f0e46687c2902f20dc40b480f906e203a3fac8370fe91f7641b87dc90db22344364863911a218a3edc88d0fb522ee45e91b6915322f445d489391aa234a406c8d51019217e46a885e907f23544494835906a20fa43bc83510ed216641a8858910b22144544833910a20ca404c88510111fbe44287ee8fd722143f5483991b620e2416c8db1059116e46c845a8027236400947ed91b21fb236dc8cb0db522be46486da908b231c36d47b191821b6a328c8af0ca1116e422845a80c31ec403047af8f5e01823d4c7a900c11e9e3d38060a4c707442e0526187a205841c786d90722193c36986490f06497e477887b91c221ec2ae45bf8b5a16fa2e0c5ad0b810fd602883f4a48716d49215233809a48ca44ec76b113932163b58c84a3a3012c8e8494f8b66253a8d5c6892355208e3408822a407014490150b58ede42d28d1c76b234546d63b591b4a3671dac8d95137809a44da2f3c22b0bcd453e01e914ea28701448a1519d809a467292ec69b230944f63b6913ca2731dbc89c5129845244a288fc095223d1436117850c8413013c104420b809e082a106c04f04190846027821088470144211442780a2109a210c0510841107e028841e884b014421250a180a242823cac76b0f291e4e3b587928f2f1dac3cb47918ed61e423ccc76b0f3118ce3b58632841f013c10741f3807e07ca2b4c76d0ad1159e3b68566875f1dbc1d7456d8eda15b22b2c76d0ac915ae3b6856a839f16dc0e743fb8b6a0fea060c04b018117de2d985f682570134095412d809a04b2098c04d026104be026812e817f012c05f40bd809602f208dc03d023504a602681288ba316c42e845d58b6217522fac5b30be917ce2d985f28be316cc2f841f1807e07c20fcc03f03f107d601f81f483ef00fc0fb440f8082103a1d3c76f074d0ea63b783a887571dbc1d543ad8ede0eb22e9c5b10ba5175e2d885d6a49b012c92648958cfe22528e7c76d239d465e0279196a15b0104856525b876a058487790aa8f37097412c8db080271e6c009432b81ae10b419540bb81760244049866e9043208447688cf0e91496621185b507ee1bea92bc667049e093437d92558982130c01852539f12415c2c89058a4a3199c92850e3828200e487152518cca02648c346958d2a1782926c0df24990fd61fa8420a49f1b84374875ea49b024c05e524b8e2616c42e88761046648ba8a9c69d016e43ac8a9829ea4931c4c311875e84c719ec0e98262a453397c1489000a1970dd491445cf8e26432c2e752478e6a145c37187629f273e4c2dd8f5a8ed309241df817505091d9e3b386dd0ed149164e685a8a487110c22483fa939b15044e65241829e05343b1523f8dda1b94917c75f0ec2056c1bd522986e6020290bc7370c5e0dcc3b051d5809a013c1ac4ffb9e563bcc0cf8e169f6316bc34c872d1f613fb633c87071f67090c6bdc3cf1af5237e8ea88de9f6307fc2f04d7b8d3a455a405c5ad111e202c2df82ef0bf20d6c3b04ccf8e0e19e42d6888f101623742e082f309ba1df24b1c7070cf21dda475c5b311d522763988c848fe722f43f948739faa3b041759034904700ec02084a908fd006e00d86650f3f00ec020847c80c71154857401b8082225401e8063003200fc03881bf00361e7c3bf8873130e24544ac89330b5a1a7412183cf1a5208244a383df11d61ca4163898f03fe3fec7d885bb0bc2226444e88e1117a208c40a9161065a0ec41ad83128f3f1e7c43989a10e620f746424873807a00fc49987151af51e7e69489328037010444a8063003201c400d820911d61e7c439877f00de0b8c038837b00c60064104803d007e0f7c48a8959128e263c1e781ff12c521ce439898692c73fb475282eb1f6121ce4a38915131e07fc03180710032082401f8873120e074c7d9479f808201bc036803b037e1e7c4d08731236a06f42ce847e8f3f018c0388019003608244758041112a06fc66789a10e6232141e28987122a25644a3898f12c619e41d98243217a1a6439681ff0f3d42f612190bc999f06fc4d08731190a00f401d921707360622475c61d0e66253a134c2690cdd006e02088950036261a458c1fb05420a6200dc73705c601b403881bf11620adc8f1801b078600fc48383b703a63f5200dc70b22d6268448381d3122a0f6433c898f0e4a245434e807100c6006410585ad00da005405d801b0bf216fc447878991da23ac3c4401b931e018c00d803f00e6258c21080b7199d478e30e91718d421af28b5c3db190922c633c85ad0e6e00ec02081bf22e232144d089150d3a45ac4ac83b304860b141e7838d104e22f4458865108a611f28abc77722ae478a426c8bd109945ae16b824922d5485e01e803b032145c61e286790e16245443989590766090c162838d0f4b1e9441050e389b648ba7d7c4f90df5388e17086fa9a531c546944e1f8486) (q (ReplayFast.packedGroup 6 0x3240638f6ca7af03540658e0a9d2f00d401c80371d2d221621c8d6890af221442b53d582a60c6a67bcd5919ee17746ba53d389b2044a9e8c339025d4f3e3d788850c2d4f3619c814d07054f2e33e87090eed4f269588778a78f0434018429b84860a6a897c43f225d4f1644988f0a78707040ea53c184e207ca9dfc0dd056d28c633c867d146143463b782d721a14ef625b84e2a777052c09753b981b602fa3e6c1110f821f329dbc69d0f0538460cf8e10a6730b0c99c53b585ae0d4a9d9c22123894ec637f8778a75f12dc9a4528d8e124a329c9c2d707b64e4c9ca53ad87520eac37686630f254eae16b83db07514ea62908594a74f1edc3e253a580ea0af29bac73726e94e8e081812aa7431b449cfc6470aa94e76161832ea73708fc997528b86e24a2a9ccc249077e0e9a9cbc7870f0a18f43638774a72b1cf41ed8792a727198c1d75391848642aa9c7c3d116614e3616b86faa6eb1c549ba51658d3a45929c5c4510c754e260e9870f0b7d4e1e1eb91a0a70b0b0c462538387b21e129bfc3d926fd4e061d990bca6ff1a743c3528b859e4a2a9bec7090ef14dee38f88c4a6f30b641055377879a090c864537586e21d8a9b9c3cd0486220c8f590c8a6e30b3c1b88314901306bc14f80d5085a085c158813710114dbe0b08392a6db12e42ab536b83de0c6a9b4c3e526c94d9e1de9138a6cb0ef499b536385a2495c89c536184620af29afc4550d3e123a9aec39d0df54a5638b9294a6b71dd48b98784a6b3495c1d651d78f2a1e5c37691d6a6af1c5c86953558c96155299dc70b0cfa4cea42ec85d10cd4d4e3988794a6a3022c018534f8cfa1dd29a6c0b711d94d2e39985f6a69304849a3c52509e14d16090841509e94d0e0a48128a68307bc2e8533f8e7e17ca99ec72d03fe3ec48f4d1e906594cee1db877ca67316bc39688c4a66f0b441d4533591161e128a8c69f22a14cce3858778a66309041da91e4a65f02dc34f829aa65b18fc3ba532b8f622372994c2c723994c9e03f807b0a9d4c9645784f08a93048439784b70a914c8e3368284a643048439791c0a63f115405b869f09154c760a7812e94bf0f4c1e48a5e901f203c36d531b845a083a98cc6dd0dca1e4c8ebc663074d05be0b7816d074a475a98bc16b07c14c560ac854f00f206f2989c15707054c460f788c6a46348c4158530f85a20c5a952c3bf254909f613e866ea61b052c094530b8f821ea2984c1ef0d0e175a983c685081d4c160b590a6a607117c971530182d6433a97fc249074d4bf616886faa5f7217c44988c509c60b943a652f983ae127a97bc71d0dfe42e297ac8ef25e71e743ba52f18cf21c1c3ba52ef81220302976c24922714b7e25c92dea5d7055c04052e988be1592973c7090e4e14844438594a5cb1ce43528790a5c71a24057847aa17342e42aa86410c8e1dd48b98780a5c31c4446252df8e1215cc90390b90aaa23bc96f5199a33213c2443c889110e1e7485490b6a5bf191c3c052dd8f5616f296dc5f9082217c296cc0b71cbd4b5e8b98776a5ab072c0f8486390c6239a968c2c507664b42969c3ef083d49ce93988e6a5a31ddc8ee838e915f21b445752b78dfe1c8494c8525215e104443e92b70be14b3e3528739088611442f852cd8d4a1ce42fb85f1045e18ea965c1bb0b514b260c98f12a58f20e420252c5845e0822961c8e70ee94b060819136a57f100c95ec83500c14aee47087492573225c46752b7912617e43a445cf8c52173a95ac685081a434a959c35b06294ac63ce88d0a55f02dc73252ad82064aae0a68128a55308ec31a52a78e0217f43a552a584920eb28efd20723bd4a8e1de83aca5431bfc2b8852b240e23443a6529f846e0dea94ec4550976226444f9191109e21b42ae848f033e13d294dd191215d4a6625d8525215e13bc434887c901320243d7480b83a6202a94bc08f01810abe3d78809055d4a560f78314a5273c4c2769068a52320e4201528fa2b21df2946c67d0ef9481e8c8879d240d4a2e38a8316a513048c3e587a6a2fb1cd403d853f0ece45f43b15287811e4742942c08f01794a0e3988790a5030b141ca527fa2b21de293ed1590ee949ee06f80bea4f3213443f52778a5615bc2c95275832a165a939c7a10b2543562ba90d4a4e3386c0cd8dfaa4df08e431a526d897249ae22a8554a4d3137c933c85f10f949960168128a4b7040c09452018e0614ac3a451ff8f5e202415851cb836206b28ddc5150a26130c09451b78aee12fc2b2517d8e2618d28b6c5290e9145ae1218394a2c716c486985d30dbe1c5c118866f04ce07c28aec4ed1e45212e425886909dd455606e80bea2a715cc9035151847e22ea897c3ef08454476292874890171c3c405432b80920caa651c033194544363b691fe851b1a7c14650b3879a42ca882c24124b502ee02580ba9b1f16bc6c750a3a3aa4802745c2a722f935163b690a292ab0f4c8a945cf8b62173a476c5af1a89238639591ca91b71dac8dd48d98d3a455246ac05122391a562d7869491a71dac8b548cd846e255218ec14d0639232e349916c919301348a848c78d12458a460c3c722b922f60ba8e8a916713dc89748a784664412452c0e3221916f62d685bc822300d408845df8b5e177a0edc03703b5076601b81d883ab00dc0ea440580721012201c0390805101e01c84068143) (ReplayFast.packedGroup 6 0x1c4c3ab8e61228224ac73d4381a29e37940238e310a1a0cf472485ef0092399c49d84db1cc210fc1c0493b808e38c449d82eb1c4a45042e487131cf61d1c4df4381a29e37942f780491cce42b41f788750b8e0e0473d4941845e46fa49fc7470b7627b243ac3ef081d14360248e6713e614322f6c83d10e914362f780471c620124733850d1cf624fc737894100fa01fc21f812d1cc200ac07d820d1bca17b426d89bf0e8e0e0c7244941927e39bc0248e67008e38c42868e7b128204b40a4814d1bca39243b38747137e26f626c8e74928317bc0248e67005a00ac07d84231bca17b41c08717081e398426d89bf137a1d1c2dd8e49060e38921c0c5ef008e38c41c08e490e8e26fc4a084db05d6398471285cd081d17b60248e67008e38c42f686dd0e2a42b438994f11cc2389426d85bb137924fe0248e67008e38c42868e7b0bde053c221812d0a9603ec38a90ad0eb61c4c6f28e611c924504495ce2505d616ec49f45ef808e38c40248e6718ca318c495814f0a0a110c2a59259025a00b4a2f85ef08454966026834d068e0cf43b085eb24b124ae49580491cce27ce2878e7893971f04088492b9cde011c71880491cce272c2f585ef29ea39eca7e8349067a397c8fa8e490e8e24ac1ec89f2a9fb318c63294f9a8be04c24e5ce6f008e38c40248e6718ca318c8978e6129f253f487b850d1c4a175473d85bb137a272c29289eca9fb0d341a386fb29f70fdc21354f9a9f61434a7c814d0ecd53ee1a6833d0ec553e6096850d00561d9ca7bc22d041953d62f585ef0ebd502e89b940b0251453e0a4914ea9e7071c0f84fe3852a3f8aa78c1f5228208d42f954ef85ba09341d352c58bee4b142f854ed8bae08d486954eb8d0a102c2eb54e98d120a1aa46c7012919539e07180eb08f1539634084ad01c211eaa71c0db25091ade35b86b50cdd538622f85689a8b19b4126824f1a89537e25d855c8c670f6c31954dd8e521e0aa56c8eb23c6537411594aca9bb1a8430e86baa9b715c429591de8d8b1c9c25d86c4a9b319f485cd2d70f011b162b890b88d871b1432986c2a9af1a0425486ba91c316bc47054d586ba4102a69c14b0255534637c8561299f42941d754cd8eea532e8ac926aa9931dd49588748a98f0b0c39787b0a4eb125c22a86910cea15c43ba88e511ba239c42691a70f42122c93a8558a98b110421252bb8d2216bc30092baa987053409754c1912e2372a5fc4bf0a25429e2b090a698bf128462f54bd8e6e4e32a5dc6090e9152e68b991a4a32b15cc8ca54b787fa16f29c6c76f271952d62bb913ca96708c415b54b18aee4ba2402c0cf055a02746978804a917522c3a452b98e924ae42ef54af85aa44ec18d54ad81d60adaa55c7830c920e32267c80d1126231417884cf0e9952a616b83a6a94f186435086baa94b1a8c8d954a38af21e42a50c23503f1527e20a8d8ea93b1dac39e949b859e1beaa4cc7410df5525e0e38208a2ff1a3c38e860922fe1e0a959c8f311e21eac44985bf0e96074495954958dda0c52a3fd47f11e5524e0f786870501524644888b6a91f4f8c478548d8c1216f2a45c89111a152260ac948781d206f2a42c2d5022e0c5a314c68508ea11f486980e50c5618a4040548385120a140f1824b006152062fd85bca8ff22a4356531184924c42a3ec11d226951ee39b8371226951e638583b30eed51de1fe9262a8eb05542a3547382d651c625f90cea6831a1c9a053638ede4d8a8bfd17f0d5551be2ba946d8e121dd2a35d467029e04ac91984fb068a51926a8c5b51aa128de51b85750ae228aaa34c62f0036020251bca2d0ae628da6a8c4290b623574207842b1aa1519e082810728cb1d5c3a986faa8c70a541005461825a517e08381050df55176329866108f14d2e31a934b0c7511fe23f865908ed003e0078404a8b70b4c16c837aa8b30b7412683aca8af0444a2ac36528a7207c3e3545188560fac089942d0805080e2ee820287030534116833d0701513e01980d10f4d17962f28420a89b196c336847aa897017c02e805919fa14c2a24c3050235511e33f8636a88b1c5c2eb54438d4a1e62a20c403106a1eeaa1fc639287b01ec2a6543b8e2a1d7aa1cc0750a9950de07284b2a74b01ec9d25435a85a044aa19c2bd046e08e43b35431888a1092a17c6530cc211eaa16c8350f9150ae0ac854ca8531aa484f542780fe01dc25954258eba18e28c1c6752305508e07584b3284301fc15e4471859e4faa234c46908e219ba1abc21f006e011409c91c4869f0d5c376834e8b87170c207541fa3ce2112a0ec7cf0245506e12981f2a833042437d5417805a107aa0ac0ef0225504e0e581f4a82317240fa540f8b9618eaa06c341066a1beaa05c3470df51ee63f587b8a8134e9c08954078b96103aa02c0f10225500e287841ea8031f0408947e3840a1fb43f153ff87de44bc30d840e8173021405c53fd8b8e103a9fdc08b01b202f29fcc6f70dd20d529fbc6cf0dae33ba9fad0c307194fce12492a5077e0b4416e93f1850a0a1c9f7c23103e9460e8c18774a7db0c5c18d823303e54fae39b8350a66b15c499a53e98e1215d43bc53e781ce43e28e3c041238d4f963b7890e97e34f945fc857117e14f962ba857318414f8e449874aa7c3132437d53df94320ed459953dd8c7a1e0a9edc7b1119d48e691c85bca7b3)))) (q (q (ReplayFast.packedGroup 6 0x50488851fd815e16c422f910d08fa19bc0b28169081647f2b06d1eb11d21de2b05c7312369582686e838ca56b189495a54eb8e2e07bc46394eb0496091c01882d5022e0c6ab03c82b072533be31e864319dd58163a085f6ac0702dc34f83d90f0623cc3fe884d2c030a7c327848eabff11442a7520f846e483aafec23103e157ee22786b9047218eaafcc337227d57562c595d4abef568420755f58872035c3d355f3889a152aaf8d2a5056d56662259598abdf011409d84a0a6af07c49ab81f2abdb01fc03c82b6abd71c4c2e855e981be4a12af3c5cb03e94f4e078814127a557960a384a0abc71a0c35f55e1828e1d1c29b4005807220dc25080050805577e1758114a59b4b3431855dd8046103aaedc6530cc60a02874c23921d1576604b80950cdd575e169803082db05b4018520b8296482aaeac43309aa17b62f68402aba71cec64252fd8ede4bf2ae8d2a51eba573e0b38163230d573629585750e9a1b4426f55cb8dc61bac3b155c988821082a1cc0792871571e3528a7eab8b15a42b584bf0b09570e0f281ceab834c1c23d447788ee11ec3428874ab7f23943d585c0a90319cca4055bdaa824e8c2b555bb897e15f42b255b9892e02dc73552bb8e56149495d55b78d0208e435c91c708e956d637f90b8ab67092c04c55b1882a17f46c755af889211d2a0ac135282956b689b95410df556ae287812aab53053419c8128ab4f34bcac34beb8b762faaa0cc10b2831568e04295a2ab4b01ec03b81bcab47031404f55a18d0a1742acfc03908664712acec4430101566e3aa875b22755266221815909fa166c2a34ce9810e0344674958a8513037c05e427f84fe196c14454018056082410582db293114ce299940110e156662e586368bdb17b429855978bd60832acac441083d564e0ad8382aad3056cab455918896103a1c0c1f1070207d2ac7c15b0eba11442a549cb888a107a421c9cb108556362248546ab17034404f558981a2561e043809e882f10b420b558584760202ac1c15901b606f2ac0c0e1037955fe06d80bcaafb188cabdc67f0d7955e6a2f812aaaef0d141a586faaaeb053c09555738886107aab8c7df036d55be07d812aaadb0cec19986faaad71cf43ca556984760e12ab3c44d0b3e1532ab2c71505a244c2ab1c017003e020200ac015003a0202183c30705ee1beaa29c13f05d2445ca298114aac301d403c854eaabf517caa7555d80920fac95f555b847618da184c11b05f20c2437d47cf8a02555a170c0ef0f861f3c088812305c60c7c1705559889a053c2808546a80f112ca0354f3845253ca3d6c0350f59555e0a793a2aaab00ec0708080907320e442147b981e21374a2840a181421ee49e1555381e20bac088540f8896503aaa8c5c92281553e0a7850102555536023954b8f5e207c1b24205808e10c42ee87af0fde0812aa4c07b00fe103c016811aaa8f00bc015840f00fa046aaa2c07900ee103c01781f4aa8703c40a084d92223044c8888530aa83142c083812aaa7f040c919553d884a109c03c953b805202f2870c07921c154e610a81c103b154de11d82330ba154d625995338d0211f2969c43f25a543a607590e8aa63082c01380bcaa5f00e421a91c498df31bc2ee8c78aa5b224444c552b974e17ec5d4552986e2451aa93c04d009e4fe232fc65f166a0f24581465f87a2197aa88cb2b07962be268cd51119aa34641768c7298af031c62b552598d6050466355238c022ffaa90c0d101453406174813f022133466688d0119c9547e17693c2aa3b051409e8c7aaa37085c8ff5519807e00ec14355158cce1bdc2d885b70dc20a1414089ed2a294fbe2d885b727dd545e06b80c918ad545618b81f4aa270bb45685511aa2231d41738c6caa230ba41758cd6a7ab0df49ea838299a3088410d8cd099b300e401b8cd8a43f070490f4c3f819a035461f4cffaa22344c10b8cfeaa23089410d8ceaa4b3110c92c550f98f213b4633550d81e2438aa85c07700ea0e12a84ccff1a260a44630517f80fa01fc1c24c078d523432601c67322fd2b9e60185fb180d2b962fe8b8495c72b9457185fb15cd541e2d885b3047618dc03e8384a28f16c42db9146998316ec66055058092011464951ff81a647faa81c6e90dea16cc2da84210a31540626e8ad09a4f36346bc87471a4d53fea7f85910b1e35c2a7fcd670b1a3592a7ec64f0ab553d62d885b7046a07d2a78c4bb0aad4d062d885b5081d49662d985b509fa108a4f6c03d13d934966728c8105d63492913c44d287212ca4f3c447081d2796a4885bc93c716c42d9806b00d218d24f0c5b10b66278c4ef85fb13cd27762d885b313ba27842fd89e4a37f1ba4370844f244d451e11981f48e1f1c3c2dd82ee9ae732f465b82eb18d5326e6ae8d7309da326a4f9c23b06f527b607e808d230d26fe2d885b3128301f403d8634871f220c8f5838e927f113c35c893b81d612ca495c16902ca00c22f7c68f0e3a1e0a286c71726810c4602283111bf514168a3853087031a1c8694311808e38c40248e670bde143419e8e4907021c5438b85051cde24ac222843f1cf60c44730492b8e2e1c540238e310092399c43a8e61128239ec188c747127e26fc71284db06223792282c14f0a0a110c2a54381808e38c4286833d1c9217bc0248e67229e37941c08e6f029e1414221854b215a) (ReplayFast.packedGroup 6 0x131e26390ceae2b12a49815713896e4d1ab88c4a92e1f1a04b86c45f08f55c2e0a9811aae1305ac1de818c89871d2426a85bc824f049c261810ca6f716bc9bd56f58a4a4474b7a84deae0f1d0c92b5705829a4722b4ac47b2d2a11f2873c2c70e12439ab81c7350e2a0b4492b92a2ae03575c37d556f8e2a0b3c1b8947b06320464ab756ff896e5ad2873c4b721cd1d9639b871506e21d92b7ec5bb08095bee2b9936cadf3150c29d812caccb15ccb3254ed8e2653b2951c2d125455bde21d84a0adeb17e41fe90d2ade71ccc2f856f1827e138ab77c19f1ce15bb634f88baa1cf1cbc87356eb8e921334a4656e9809e01442fb56e78cda0a0a2e8c68d0ba15a9625c96a4899f1c8c16184ceadcb05acb1b4d399a721272b71c3bf26095b860e38354adbf071c10556dd8d1a180438f85e0adb70ef498254bf8e7652fab6cc3db25d95b5e1fe9666adab05aca5a42f185860bc2b69c0f10221139e01a803909cd5b46429883708095b3e300871f0e955b3634285d2ad6b16bcb5a4e23805a00bc71153718e2a4dc2b65c28308ba501a95ac717256934761e080af289a46a2178c703101a224c26782f10e9a136468e56c9897e1beab63c02f081653b2b62c2db00614476381911cad871d042fa56c18c9e0e42b38c7032ce15afe207847ea23b1c8488e463b80f618eab5ec49108e95aeea469491a9221aaab5cc8250ab65ade32588c4ad6b1cac46256b383f60d6c1a856a3815e5a9cb5156b18bf21432b1cc2d32c715abe35287390be55ab607e811aad5721f444188c523d619341ca44cf8e06133a94ec415253a2382b54c5792c8d5a9e1e081b902325a1ab52c4550ab55a8e3448663285e53a4a8c96a183d243cab1cc2472c715a7e32c866d050d5a769fd818cacbf597c0b8569b807e00ec13f569982e203f40c856978af253829a3c721268d5a56252840ead2700b40b85691a83205c29b5c71726d5444e3409112a70b1c8c9c2568f8e7e253ab46c07b00ea0adab45d32f2d0a5a268c887f89efb078c1434f03820656a2723cf7d1c8e3c0ab43c0af03214bb61dd92ecad0b12e422a855cad0701dc03a83828ba3180435644738e2e1742235c46b08e619bab40c6730c125234a4886acacff194cb3ec66108e959ee11b8382acf31124207567787fa11d2b3ac6930d59431e7288f8503323c2a2e8c68521a6431c2e8567387ca0ea2030c06110b21272b38c7210a4a1d32b37c5f903a21742b36c155023559ae028841d006159a6116820aaccf124423f4897912e22d2b32c4b90ab50fe61fc84c8a35f46bc3368568a26744cc919851cacc711fc23d80412319598634b8415253a178ab2fc02909914aee38192baa18f079c86354ed8bae53b40f8565da3ce178ab2dc8ab1169596634186c0865b07fc19682992caf1ff440a48b18d421afc458894ea92b1b74a4a56558f5622a42df82590d59594e0a6812aaca317e4356564fa52e030404883acac9b0744b25416f88be1a040b7564b8cf21c1c2df56498d0612a405788c708f6078c8c65647ac8624ac2b38569098e11940185645840e073ab21c4c508c61592b20c45f2c7f02bc344847cac7b117c8bc5109807e01c401e806f22120c4a9ead3d5062958ee01783f7258958e60f181ceac6f0b449525477895202bca26847f28ee231a879c4ab21e558d6b1a86f90ac958d62b485650dc6131418a81e3125558ce3bb91dd23c958c634182490501523e304948f0bdd58bea2c92a503e551fe34786730bde1824a3f562da72a198cb09562b8e621e4a8f4c1ff23d258a62fe8fb0ac134b5c46e86492c11589e0b087870f0a192432386d12409589685f917326fd52c625f94b0a7e30b5c1d647f58d124fc2131c3b7047e0a9c85f82630fea23a296bd2d70f0548b6257922cac471cb40ff91e92c3d5886a3c91dd2701587e2fd8fb0aa471824a91561d86ba1c8c3a555f185ae57c2170c13505c151a631694688c531c4c31453598ede4d620b7c76f02dd58563349614a5eb19d497a560f8cea583a2f6c4350bd914ce0a08532aabb10acaae40a1842a0282102c21b04090c260a98308aa2b1954a8a51df8ade477aa2bc13f28ad4a663909298a6931cbc9a452578ede495a86dc72921b553ae1e094eaaacb1dbcab25401a32e5002adac71d2b6950fe228943ea7ef19149fb53af8e5e4eba8bec07d22f93a2e3498e8aa58b1a9496254dd8d1e5372af0c43d2bc1577e09f95dea41701349055553827e554aa8fc2152a3d54c606e9530ac3704f408942038436080aa12c23b28494c461de9310a7ff112c9ff52078ae6481a953c71f254d566611a9598abcf08d4af35411846a5042ab3c1592acd58660a4956eaab31664aac540f846a503aacbc22f2b2d4f0e10a93c2a91b19cca46544982a651222f2c4450bc911c61b8847091c31a5c47054a78cfe529aa01c44128054ff622593fc8173031405c53c184624f029ecc0cb27b14f5e06b93d6a7a305349e846958e4a1a52b0bc22b041522ce1f988b2914b08dc45248d38e7a234aa4bc229292d0c46021831090eb10fc43a54438e72510a984c71726110fd622083f4837f195c0df5143887e450a894c03f2251436e1e590db22c14b1639c92c4ac2b506404b81709c8f0664723561387b652a297ad2f529b9575e16a95d6ac2346348fb81630759583e96b94dca223)) (q (ReplayFast.packedGroup 6 0x35062b987899a8218fc32287890ee958ce0ae88c0a3434ebc43491a0899f1c0c1ae83b328f258cc471864d099d522e33a87030eea52ac47288e30f56224ca4556bb8c125aea9a3d34723f9131e098919d098d5e763049654af37091caf35799901a0bba9fbc3b327ed1f9634087e485e31c8c1ae82f0af2f19d43ba579580ce046aa55c5ad26564bc29fbc35d07960b1c38e94ab27ee133a9c2c3cb058e15ac0ae93850f095e16bc285ee882f210420b529988aa4a629aac8e311ba23148d39354acbb16bcbca486bacba21aabcac6012e354bce97988d0af274fecaf4847aae7719fcb9d5791af2223c426588c4af231a3c97a56eb82ba433aa5fc57d297d53f6a7e8394a9171c0c30496ea89a31344a4555b184820ed4bb791dd0719522e304948b29194e168618394a19308bc1074d4b83fe5b72610c3c9058e12e40b0978f0aba193c3258d4b219122be1528af90e4622bc5d792df173630843a283d72f022adc1be835d2075350646188c511de238c9ee4c21915e2ebc1528af916560f2cad8872323e64b7c4778b9b218212fc867815d118229aa457cc21171e0a9457c84b7115e2e6c9038867269122be4578b2b18422e3c25b82a515f24d24432c865119e0a9457c97812ce20d7455b48af98422e3c3a28545054a2be41638525096e1c8c38183c9269235044574c21854a2be439187030e761e545b8857d173615cc25c806310fa2204473978f165630843ba92ed0c7e4e1455b578f87920b1c0b096aaaf1b1c748dc50d9a1b24612b8dc703096e5c6abc5c5b30c623632bc4d12906a95bd625b96f485e70b1417950d1897e4342bc3d4cf16e1499e27192670aa95e1630485ad0e3a1c0c47988f10f56224cb7588c4af071a6c5b856b782c24ddcb5588252d6e1572bbec4bf25d15cee30c86bcaddb1db46b8973b1cd9533e22a96eca3ab16043ca42a5854a4754a6783c52efa0b5c5d78a6b0e3a1a743c188ef0f3a5e0455b90bf2ed62842bc0c98313025b6abbfc66305095df615283e3299d434e33f90d2aee31a6c33e95b4a7bb4f743ba55b18e8a1514bbe8b8ea99f533c8ea97712b62533c3a2854516562e3c1e8977d8a4a41a2bbbc40b07f556c6a6791d52b625dc616b816b2ed64d945088ab72c4a29aab04c16908ca15b2b02c69b0f011a562fe8694ab634754a6784bf16562dc422f90cf02ba0f448928a1125c657a472f80b714d5533e1528baea8fb1a0c14253478cc646a26bdc3b5048219f46bd527d87660b14677960928f147561528b9b2ea62eba152c2a524fa1cf41ed898105ae47540b594cea4fb0a941ed82d7273230863818b9b16e228442b9867d24f90a963b58c2128fa0f145958981130629ac1529777156e588433886750cf22eac5d386a323f90a9653583c52e8e2e3c29284b70486260c4bf89810e7a0c7c5b880b70d3e0a9450894eb174e16b433c95b117521a9496d87fb0ca20a7c22981fb2c0a1a2405792d308f90a9634f80b70e42149425b8243076a5dbc47288e311ba1ff4434889321ba4cbc14f934709de59c488e838d054a04e41658204a8fb3084a3e97452ee14b6e3908525096e21a444984ef25b64472bb8c70316562e3c55b84b70e420ecc1628a6b079a4394b10547d8e8a3084ba285450e7a2cac5c784b70a4a1c845b8947d11c6117cbb78a1125c629ac93d8e59879a02dc72c576f876a4f2a610c7032ee230841e28b2b1302260c5cd8a6b0ae642f455b94eb2edd42f61d990bcaedf15cc5d392f111ba469c9368b70a533105494c527f858a4caca3c4c218e0630845958b9b156e5dbc2b983b324fd5dee8ac96fa984347d4bbd873d059e1c0c5d58675173615cc9038c210eea22641ad88dd06a2469c0fd80632dba2f7abbdc73d19095de686e936eaeef0f145958a11156e29ac33e9620984319d4381877511c6237444991a72d9e30849368bdeaeeb062c0c8808d02e154c61159530aee70f34b105771965628445cd83b5279623748d3976ea7230f349c8576f82c25beabb6c2d72ed705ac95256c585b25b128d0c8f123415da682c90610e8e40d2bb3c66d08c61194a8c8030aecb5d14b9c839b2ebb1984bae57638e761beabb0c3dd2e895d7e8ee920885f70bec37d575d897e15f42b6575b8cda15aa7b5c03f007a0c6a77dc4cf104938d67b58efb033238d283eced1212a136c83e45e383fe178a3a0c741129d5d66304948d09aa1d223c4c78911b958363ce8778a9572094a5546dba7ee1b6c46291eb295723c4a5553f78c9a4fda85ed60d21795d5e0be847aaeab416482884db1d815d4e38e92deaea3111428a574f8dc61472ba6c5170a2a1304210574b84560adaba4c16b26c95d1e22f95baae8b1cec2be8794a84301e4a104f199f4239bc0cc8f18ae8715943758798ae8315cc93ed27d00c55cfe1de962cae7b129c207573ba5de444ab9cc57d23655cde39e8792ae6b02b415b5733877e28dab98c16b07b64d92a3ec89310d21494a3e47e580e6010401d806d2a6a1f92a3ed67106b651f42785689ad124cbab97ce5b1e1e06647c55135823a44d2b96c3c105a20924ae888c703c6584289ac35b22695caeb4f847cae5305640de57278492584ab92c2a12e47074413f463babfe114431d57218ade49b2b8fc2cf02320dbc18b571d8d4a17c2b8dc72127b64472b8cc041007e175ab8bc73b0a25) (q (ReplayFast.packedGroup 6 0x15146b78703252a4f2439182c729560cbc46288c311c6219c9a7934912e535fe381929527921c8c16394ab23e60cbc6bf88e3269e1dd4bd889730c7e1a8cb8d85f929ad35fe3818723058e35fc46252958e061c8c163832f0a4a35fca5588c511c61de49a783b312e72e444b98975156653ac50651f383de0cbc8f984b7173147ceb1a81ef065e47cca4582c70d021c0c39194ab27922edc56092950e2e5dbc99588e2ac6b07bc1978b98a91714945cc44f380920114279532b90be224cb1a51f383de0b1c391870317820cbc5cc8525096e47ccbd88d7f2655463ea4592f0899f01c401f803d00de0e0c189432f865e133c1c3831f2ec1133e267832f0aea52c415244cf899e0cbc38181ef158252c4bd793c8899f133c2dc82e303de0b1c1e495b12529133e267832f03de1c8c5db92f111c6224ca588865240217f45de86a10d02463a9a3d69b0eda4d1abe1c6190ba55eb626a8ec4a91717f4bd644cf83de2f041978723058e19d41e484cf2b622b0450d94b110ca15d4a37948b11c62edc44997cb0a19498634884970d55463e29588e311ce224c3d09201231e164a197d385065e1cec1c3831f07ba3212197d385065e15d4152857b24c21cec1638387063e25f45d0867514d20f1cb1095b1156a283c1e096a307ba1e62be0c6a50be65c740fd8411053e5ee6246884f0ffd134638184d123e55eb69589200ad634bc4a609628a88702bc13f432fa70a49843818723058e2e8419788650a56522cbd653f7892e2dba197d3f7096a4e149308ba10e061c8c163857b29165ec447288e323ce204c449832f173e1a3430085df0e92104428f9716865f4e149308723058e522c5ce873b0e06510c1e295b1141e0cbc9e487492d622ad2197c4b512f225f4391851f0a2e0474197835d29d62ad29fbd38524c22e843818723058e4fdc432852b23e65eb6bd888e716de1e84bd653f7a7ee4e12bd8c7750ef24d3c33a83b3132e26545d98abd29d6285a930d2610ade4fdc1525785957a291415389faa9fb0d7452253f78af61cec1c3831f27b70f743ca53c98e460d741d993c90e994e160f78ba50ae6498625c87030e46498294ac9a1134a2edc56094eb143520d641a87c9022149861e494fc9c3f0b1c70f51f38b5a4f6ca5d51a1976e18245e047898af652923b9c51508825d320f7c1ef23e50d8696d8b9086632fb42948be883df0f2c39182c70dfe5ee40f78a0b1a82283c22f87890aea0a94a5891a1141907be37f82c70e460f2c4788813066223cc3d5926127ee07bc3b98d4112d22e0c33c97c117020d84a3b8b868ee707bc37f88ef0f3a23cc3d5926107960b1c3b98b9d16fe19e497897850aea2e84a3b8b9a8ee707bcbd886ff11e622a43d592610e461db422f964126061e241fe8491088e1dcc9a0840f098a4e1411e8649118e46a40e882a10d6e17043588bb283df1bfc478889307961c8c16387170d0e1434b8c85f90e960d6c0f792951a8225bca7541efa4c21c8c0f752958e2e1a1cb8c897d29d507be0f792950df2117cbe188c6a7ef5ec41d986ff11e622a493083cb0e460b1c49989371562350455a876d08be4c0c34497c50f1212448fe87730aea198c34582a5235252c425482a10d624fdabe6d047207e163c7c057cb8bf24802be4c4970d611e261e582c70f1152de35f93dd88ea17e4a5b47898f1212d49c2864326b5233e46888cf0f3a42a49ee57c78aea4252be2c0af08be4c0cb208447081e00bc1f987f52f8708f49c257c18ae24d6abdfc2a123515ef62f788f11126300c2c594ba8663011c022833086c30f2c2f788f1112623cc3d58723058e16b4380947f291e300ca4694bb118a035c1b0835f086a12ec28257bb83aa1702bdcc3b52f615ede330847caf6b1a7412188baaf335e64412561d8e0a5872bd9c2410cee22eaa5dc701297559f62a596278d0212a422884492cfa535a930c3b12f61430e93090c32c4d5ec639186ff19dd5ebe2958864af5b125c2c951618d361e0a677c2c7079633bc3bb91612f295eae32c86610d7909ce2d295f30b4d099e13382730cdd57d635686ab2bea1d22bd4c0fd2cd95e9e25486c2af4716bca0f8fb0af0712a42d353f787964fdcbc142ad900e0ab28d0c3d723414e6e153939aaf0f029c230847aadeb1a148c696f500615e0e8d08ad6825b05240965781816e3972b7ac40b08e90a96152886515f158d638196f4a73b117cb1a51e5816e4d7a457c35d27392196bc383b10e0621945cd85732f461de2432d781175e47944579787073621945c7975daeba5ce2432d1e510ca4ebabc0c7232f024b7c5cd5781915e1c8c1e297832f0e0ec48f282a50e8a23c4bc08ab706fa0bc2bd2c249056d5e1e38197a7173615ccbd187750cea5e1c5d557a391ba469cbd15787af4a2ebcbd386a32f0d5e9e8f2898313024c12bc1d7830f055e968f2898313021c8c96f930517355e1e5358b9b0ae612e439187032f0e4d543ba863f118a21f4bd1c06316e15e1e340857323ca260c4c087030dae0b0c55b972d142219f411f934f2f0e23928f2c8af054a0f7277dc35d099e190c31f8efb23c95e5667792d69a8312e46a0516191ba192486e91609d1718040ff8e8aaf1f043c18957598e065d62b5cc01f2f2953f616381612f1e5ae4a7e57a1820a04c2bcfc6830d794cc61da933123ba1df2b9dc6a12e75) (ReplayFast.packedGroup 6 0x469c22c400f8e2e14ac2ba92071112164c24894db0ff212e417186fd27d251bc8a983b110fa217c26f84e307fa04f400786710c8648345b980af14da11e41e6866d2f7e4cba22cc5750972481c8a996fb0aaa222447184590b26217c26f84e3086603c409e8835080942bebaf976e93135a24031460790fe21349af42058e2e261c4c589890e3a181c1528205302a1b9437186dd2ea62e74b6d90cf29622cb4c0783e321462dcc05b81fb11b1262610298128f335a8cb964607840a1c5c5db98150e2e2ec434c871f0a5615d417186fd0f322cb419783cf0f06233c4c489850c0e23d23ccc71717621c7c302d2df3039105e371930083fb1a6438f85af0ae612e433a8601298253243ba918325e6011c0fe852d11ca238c14591e71152533c45d885f1126177c355845909ce105cafa42cb806a00e42744205840a0a94c0a87170dfa1b8c5d8871f0d320b2c32986610d462ecc5b9860125762e442bd86052e2e147ca648573236e2e72302c675082221d42ef916f11725af435542cb8dba0b2c5ce87910af62dcc94c8b9085971b74a514205b02a1c5c38a82e30b1215d429590af065e5b445d88989130a2ecc38f86990d466084a378641040a0b2c5ce857d0a8a3bec5b942cb8e3e14ac2ba92a1240e222446886052401081637187170d462614121832f0a561bf436e879925d20f145ce8b730972477c9509207016e5adc0a181b50ff22124468829f091e0b2c1029200b0431c7c38b898513120cbc295857505c61bf447188e71126181e3d092010e9a18163038605303f16542c9814301aa552ab68c52b0aea1c5c37e96d0a15f14ac2ba87170dfa42bcb68852b0e2e1b845968bb30d4615d48ef8595173a22243ce946f2c7a4832857c717215e2cb438b981d8dc64c045ce50af8a5615d438b82e30dfa481c444927701aa06cc00790af2da353245d8400f897215d49f4934f22a60ee443e882f10be1f0c41b84e309be0444219800ea15f12e447188dd10be469c26f926b215e10cc24f84592da1606e37286e3077a05ac1d6866d0ad9606605786892cb9605e35194a2b02b1c5c536571b8dc61b742bc971b2945603ec078b2cb0271c5c5db5811865e2cbac07c32f15f5532638f86750c025322a60c6752dba53043ba580d889a24eac05d68d23e144d637e86dd10d2224c27891350e995a4647988f10f56224cb4858098ce61824c02580787ae2bb2542c6910d262a12c02c6ad2d0222e426a88932975548e5d18609173930166008c090bfa3012573d52315cd600e9958af6aeb301f403d86350ecd173e38985ceae4b188c36145cf8d461cc42e756918e3a5d62abec19d1ce9505622184228d6719d4304964b2e4a1aca8f7c70b24e9173e33f86232afa49242e786bb23de1d8299ad5d92d214b0e07382bea3134e9ca0a488b9116462499a878711021b1c31e92c2b003023c0b857ff895211faac2c44f2b095ff673c81991e415fee39391b8aff3125c33a859311be1dd2bfbc71d0f015fd615086c0afe70b0c38888c2afe31e1c90388eeafdf07341aa57ed8456073410452f38e0619d42b992f322395fae426848ea43f085490f57e9825e04a439a945eafcf1d6c27d86faafcb0b7c1d757e381c60afa51dc4b909bd28d651a94b114751f9622f87e4afc307fc5de569ba4da2dea9f9c58320910bc69f98a1b0cfa1bfc4d289a12f9e2cd4b4d8ba5260a0bc41d888e30eed5a6eb4d857317155a6e5c58b7b27e6286c37f934f11c60bc45d288dd234e018a178c9a513425f3c59a8745063e4c14b6d83b117160df41788ac0a7e726944d097cf166a0efc98293f32fc259262c1909aa7e726944d097cf166a0efc9828ba516f61d1418f8b8b0ae64fcc988837d2d36411a9f9c3bf049246a415086ff134a26849f98bc123421a448c153f3815e1a249f98163077e09248d488c704625924a0997dcafc32ebcbefc57517155f761f29398afb7057495157d9897649aab1ac6812c695f5e07787acafab0ecc56057d3a562258a861c3d121855e2e2d8978aadfb10dcb7e56c78d0a5b1a889c76d2225591639391608fcb208c3f2542585b259129c4c67b27114ace22894248e031c0495952fb8e0a4beaaa6c0372a995f4634086bcaf9f07bc1978b8aaf9715e432986592f8b528cbd8c6eb0ac95ebe2bd91b2aec35ce433091b6ae3b0f148d1571b8cc21592b4dc35d15814d5625c857326aa1df431f8641118a21f4857567d8e725c72b2ec4a908f611fca17845d2b22535ab1ac4a90d8156de3fc829eab4311242a553858d021aecadb86c0a66312a4bc185a1037259f277dc0b72dd93286248847a92e712a4bc185a12c4e33ca268c67d26610cbe65084d1065e2acc1d98efa90cb18fca3c44d192e613442ba886489a34e144b9832f0e460b1c18f84d09943149425b832f0e061c8c163831f194113461c384d10af24ba437593da89a315cc5c684d10d4612a4a6b85f92e3616b42d78b9d294e2e7a268c57312f225f45c68ba10a4a59742688b9f173a1a9439c94eb141e5dbc96d88e2a70b0cbc0f795a1270932860908ca0ab430e1c18f8b9907c2131c1e493c982423c4a650d3af10ce230c6bb931d194147ce2b98ba492e725cc25b84b9065e2e3425a91f30e8a4cac43293498a8a14ac84a532b8af24ba294ad4972b4135fe35194d692e74a5419787451afe))))) (q (q (q (ReplayFast.packedGroup 6 0x15c467788f1112623cc38e83d92f7a14bc57280f9001e30b447988f1112633bc477879d12c64bc42b8871d07b25ef4297860f0bf219e43d585890efe16b44ae83b52f6a2e1c12183d901f21c7400782e30dfa1b74350894f0be207ec208916511b2580c05a80b10562201c40187e708b600441f697ba92bb1b8c36e895d15d62d145a4845f219e1594350894f02d205942f882072cd61612297c3b1001e19e43d580f90e3a16b417186fd0dc61d2c3a4964b0b7a0d6c0a3852f03a2087c1fe83131df62d145a4868108be433c0bc847c9df75ed41b283ed25222062677cc2d11de1e74530800e985b03e438e878526fe58141e88a5a985324ac867448d91ba06ae86e90a907a228ba07cc715171203e40078679035651bc46e90a909192d768b9878694c319e4a37492d8a424ef20d5c71503562f0a07cc1ab0e2a2f0c38a80f914c224b45d64a8f876a33ba496cb5d001e19e42d68715151e59145c48a19172e52c44968ba2984b45445394a8f8e2a0f645394a6181f21c545478a61078a4bb4604cb33079e29ca530c71516f22e2400786792c8a2e5ca589195174528fe11f837e81f31c545d6800f11de1e7497880f90e2a1bf45308a3f11de1e744b183b111e61eac33c8ba3133a266cb6d947716665dbc50c4bfd82ba114cb324a2f8f0e1e1432491e0835706ac3718c170e2a2d740d58a2f175a2e242ba80f90d4615145cb85211df629ca0d5c1ab16ba1c54517800f0cf21bf45c4860517592a9612194ce952b15c42b98bfc945f1c545bc8a2f0e2a003c33c85ad152a2e2450c892d94e608fc4964a958e2a03e436e86a329462e8a530c7150ae62e2251cd19d27a204bcb0c807b2c5e0c4a517c0f90e2e60624fcc0630ae64a3a496c06310fe533c5394929ad561572467c4a90b51232e3978c2090d701e403e81bc8a4f12dc29347cd81e20b348b545f581de04d43e645278a42137a291c86b09e903e638a8b8901f2003c51c86730e2a148ca378bac8a47237485488cf091b1c5460440f981f228bc0d5c715174503e64678a390dc61c542468b5d01f252c454a40f98b121a3c9bf83d9016e23cc47788f50ffa43043ed90cf02ba05ac0d781ab026e148c460829b22d60aac07c81b721f6048a291d4b116a51236371800f16ba4974477879d0dfa19cc34787272172123420a85230dba1c5438b841111e61ff41d8930113aa149cbb796550bf217d40fd8a6107b2232a293c7151431148e38a8bba891b1c545ae925d11de1e7400792f111e221a4479884d0ffa1eac37e86730e4e12dc17184f509de0114293852309aa16f42e085fb091a2a94007867316ba497447987ab0dfa23bc3ce92f111e221a439384b709de13542e085230a4e13d4022884d0ffa1a3c85c83b10e2e1c5437186dd2dd60b8c246892d12525b6c4ea8a6113f20f44892448d806e1a3cb0183d9016e4e6c90f849b091930269bf8a7296cb1c9c96f4a2f8e2a28bc5c44b618b5a0ed4bd988e512c52d7638a8b78945f003c33c88cf0e2a46545bc4a078d1e1e1a467c71516f2003c33c87150dfa233c6048a072e8230b2503ca2f0e2a233c20b8b64919f28bc0078679140e1c5437e86e3119e2d2c5ae932b16c2303460b8b5296bb19e4ba08b5c919f1c5437e86e3119e49d49808ba2982f15f49744a8f8e2a2eb2517ca2f119f003c33c8a070e2a1bf451f9741175a1b8c4674a2f940e1c5460b8c09151e125c348800f0e2e1c5437e86dd016e0f341218a2f0bf25f045734a2f879a49d45fa867924c222e445a883f0fee16f49cd83fd2c8228ba60bc00f0cf2281c38a86fd0dba15d46128a390d2249d424b946f11ca239c42688a90f4249842c985f90bf6147c53980b7079a090c24697c1082230a4a5f8c16984b003c33c8715177e303624b946f11bf237c86a4bcf858e0484397932496b31cac94e4b4fa74a47c252ec15d0ab928fe38a8b8894731c545df4a31aef651ba503c715178527262d68573299e239497848cfa6562e8a302c4b90ade5332007c7150e2e003c5da44598e5233ba1b0c693016e4e6c24b97b8840b469c86e90b2801f003c38b8b82801f6054007871d06c20a9496f852b0aea081438b86fd0dba1a7422c88cf0f06480447988ef11ea17e43fe879d0f4251bc9a786430ce219d42c98491116228fc9818c2488b30f64007436186c22374854800f0e3a1c5c9c18a6c86c3081438b86dd13920d841e089d486c32724302800f0e3a081438b86dd29620d8452e8b3d169e281cb02845907b223cc35087fd27362d8a1b0c71706c1275698196412d4e1294255804110ea103c01196a3010217dc11785f09393003c38e92df0e2e2e723ccc6890f31181638b800f0e3a181222cd25d25b623c21b0d76f1425003ec09820525ca003c15298130e2e15e422c83613026003c15285790af61b7410286a52dd21c5c37e89c9181a2d644ea92db11c64d3c3ba8a390ce25cb24e4c361001e0a94c09857b0dba081435296e90e2e1bf425c9153169e27245e794cd0ce25cb451851538dfa1b7495b92db0c82238c3ba4361801e0a94c0985790af60814352871706c2604c00782a50af21c5c22cc57317390d8636e8b9d02c24db41b0887c801f1c5c0078459173920d633a946e88b31164c0985750b121c542be934888b31c5c0078b9d0dc64ba2007c52b05c61bf4a6d800f11ba) (ReplayFast.packedGroup 6 0x20fc3d588e311ae258c88e930126062d541da8a34861f02d45d281270cda1a0420e80b5001e1bf430284a9061d2c3633c923915c9181633c8604861f19e41878ae493df19e4ba0430f91ca1eacb3b85bc824f02d400786e5024e0c3c4f78bdb15ca23748d396fb02ba05841d68b4093df003c33c86fd016a0c3cba08ba4861f049c370841d01f2003c37e91130d420c3c2adc2ad054a19e4a37857511ca238c3d5885f1126592c900875103a21b441ad978f09c50c3e20e80b501f2003c37e94b1061a0ff433c85bd0f56235c88e8c190e3e522c3a4430d8d0212a487d41278dfa003c05a841d0d0219e41d8896311ca1eac2de83fd13de12a487d91f30b121a9c4118475001e19e420e86fd0762258c47287ab0b7a0ff423f93fb11c6224c18780f9061a1c8c093430d8cf216f4200964b006e1d243a5852d09b61a547648de30086032c90d41278cc203e420e800f0762258c4718893223a23748d38679061e0c3405a86e50dba1b4438f8be52dd22c642298b0d17aa2f6ca12855b231a05740934b198dba1984b7486fd0dca49b46098b19284a46340be812697cb2f949368c2aa1f7117c23a49ef801e19e420e86fd0762258c47287ab0b7a1004b25803711ce1e8447188930dc202d407c82e3054a0ab42ba92010ea21c7c391869521f6444c35089ef303d43ee37e800f0cf202d43024c298d021e64b9a965c97fb02d45d24be78cda11d2302cb8b175e2e943028b7a883b107400780b517162e942b98ae511ba469cb4d4b1f80c62f9a521d63717fa45e220ec0f9001e17f405a841d1779270658f832f16cd107605a80f90dba17e420e85f10d421c5c8d0441d81f2003c30480b50e2e1b8c43a841d18164c04867964116ce05745218aa7079a42ba20ec71710ea117c34084750dba17e44a7845f0dbe1a0489581cd00a202d43718491095243ec20e9125138230a2892c00f0cf203e415282ad0aea49cca3750fb8dc612a422f85850ac942ce06e974a98275d046094efb8cf218243498c03054e6012677c5750a562984471885f0596239c3d0889311ca1eac33c92010b7a592c3a886d10e46100410f84e3303e000ca2b4c2d816e37ea601c6090d260a9c8c14b4587ae2bda572c57325e1296e2fe92b892bb1a541b248b1968a15c45a346958c1e087cb25445b89524b8a156c52b0549047e33d9150816b03e4156800f0dfa02d433c871d0bfa474c47988f111de1eac449879d09864bc205ac11f0dc6116c52d845b001e03e438e86950f0a1bf4156867926b623c4b48811f016a2574152445b801e03e438e86950f0a23bc3ce896307621bf4156867926b623cc3d588f11126130c2fc969108b64b7c08f877f0dca1b745cf8b2917420f94350894f2fa25fb41d3469588b603e438e869511e21e0434d83d715e11a5622d82ad01f21c7496f80b5054a003c36e88b111de1e7497896910d2a2b941eb94b115ed2b961eb8aff0d424b6c57a48b188b603e438e87810d364e1c578469587ae2bf222dc11f055a1b8c22d88b114b603e400786790e3a1bf42fe91d30d2a23cc47883c50f56224c261935a94b7236459748b188b60ab407c871d25be003c33c86fd11624d6c3c288f311e21eac44984c30bfa2e7a458c45b055a03e438e92df078a2e7c34ad1d30d2a23c2456c69b0d3a296a22dc2ad01f21c7496f800f0cf2047c05a82a50b5a1bf436e845b078a4d6c3c2969111e623c447787ab0ffa1e744b183b112ba2e845348681095251dc34e8a0f047e22b4458845327b9257607c86e30dba236459886a129624b6c59348d982d65d6c951445b81f21c7422d88f111b21e0222dc6dd0dca0ab407c871d25be003c33c811f016a0a9437e883f08b6236485c8781076223cc47787fd0f3a4bc4b48895d07b22b945948ba125da0e9c35086810952513411e866d116202b4a5b8621056d2b9657294b1164d2b960b583a892bb296453396d514d1236634d869d14c5047e07c871d001e047c4ae4695912645bc07c800f0dca1b7434a96b3254d0fb60a181b723860d9208fc0f903de02d415682a50e3a003c17186fd07da19e496f83b5141e0f449ad878511e623c4b4887ab10be21a44498a170d0212a422f94b108ea28341fe85252e2612dcb3885c109ca047c10f945688b703e429284b722690fb61d880f90e3a0fb41e8878511e61eac15680f9001e19e405a82a50dfa51da1f6c3d1055a03e438e92df001e19e40f78387016a0a943bf86fd0dca1b8c36e935b0f0a5a4457f8ba1132a265cb5390cf260652c487983e327460db41a942ad81f21c7400782e30dfa2b9422d895d11b22e1c1e8871d0f0a23cc3d5867903de16b41f6947f291e300ca4681470446035c21c80051df60ab246cc6fd001e03e405a845b11b21eac57286790762282ca3b8b8091b31c7447988d895d71a2423a4ae588b603e4007871d076a25764b188dd215223661e8878488b7116c5924803847a5f6a22dc0b5077a116c479896b12de2e049828b7f0f32282c00786790b5a299411f94cf16d5116e9bf8a64816b02d422d88030ae21b8c403d30116fd200e22d80f90e3a003c37e867926b614be1ec8a6488b702d420b877f0b1215d4b2443ed8e3a5e349e294ba856341ac0ce8e70816b003c05a938711de1e7453080f9016a07bc59240b599de299461688ef0f3a003c07c896325e2)) (q (ReplayFast.packedGroup 6 0x15cc57288e511c61eac454885f11260b240e249f1a65629a24eac0130f122dda306c6dd002603e422b88b5054a321400787170e2a1e548fa857b0af218c43068bcd1522303c05b85fd1cf641c494b83cd27262d32306c00f002603e422b88b5054a1b743ca857b23ea321437e89ef14f22f4c0fe8bd08b7b100430685bc916b275400780f908ae0c3400988b513b72dbc4ed86a516e9276eb9c8b6c93ab003c07c845714c2239c3d0830d0aea004c45a852b05c61bf42c98491092e33bc2fc89d513a22e545dc86a52e7127565d089d18d4646f245ac457116a1bf44f7800e916b22d422b80f9001e0b8c37e849f8ade14ac25c885f09be10042718ae529b6481c46e813d1112469c93b936d01aa03c408887c510aa127c3048cee916b115c00788e314c1181e340847488af22d45c0800f0c0e15c497888dd234e115c592857123b2257622a8b6a8c0f181c5bf46518782510a303c607170e194422f88b500261c543718681182e1514867979312ba39ba328c0f90ca214a400986e3182e2df24aeca65016e2daa458d18124c11ace0b0936f0db2155a328c8b51701181e45a8b81001e03e422b88b512ba194459b8607001e03e422b88b512ba1944359460792ba22d4007860725e2258c1da8a368c0f1bf400780f908ae22d44ae865111ca29dc45486090cf21a4c3568607054e28da359c6090d120f0405788b125e223943d588a9291a592c35983fd03a21244b4f8478916315c45e346518c1219e43289261117222dc41f879d291a592c978896307fa07442b888b107620ed451580af0d125caa328c6910c1219e42d68bed168e2a2422a824316c20dfc3288a2d116e20fc05786ab2dae52324aec0f9001e182445a867912ba274434889d511ca22a493086ad0d562a241538491260628b24eac45f01f222d4007867900261bf44b183b52b762e043049261117220fc449948d016a0ff4b208a2893a303e40078609116a004c37e845f1792274445c8893016a56ec5e249d181f2003c304867914ee1a4c35686ab054e12449818a1c93671a248ba48b596d6003c33c845701f216b437e8b2513662dfc22a8a650d3e2a9412188e51156223c45a896307620ed450580af28ee2e1ca4696d70d6526ceb8d801292bb115c592441d883a1572401c3b5241220068ee89628fd7058422a8aa5104e21fc4009376823f0f340b084550fae047c413887f0fd5200636c855c823f06cc05b869f08aa0f3412185ad0ffa2134552811f265e0a7c98f8673042e124c8ff47d782c2115487687d7232243043f5c55d0db245aa3a5c721082a1a5c52d44cd874a351222bc6e50e2e004c1de84572e625d24c0d857d0999181e6018a0a88af004cb9f86e5077a442422b964f0c0e29943a583bd0f3246ac034806505791d2e15c8b8716d6282c15388008c0f115c1de80130e2e1b9436e86a30f121e4c46984cd9472593c2664605847230a2266ca6516fa2bcc5b584c3824230b222bcb7f08ae15c45c04457801e16b433c8a6525e2239446e91a716d61154a6788030ab1107644187dd035d105e93d8e5e816b1c848b64013816a004c5c5430f876a286a0ebc0b70c0e49b2093c4450841047e2d6811e8027003c0098ae5016a2e9420b80b5166a003c0098963076a03e433c946f054a52c409381d7076202d438b86dd17322dec50d92bb13aa2ef20ebc0b51781004e0078679024e107405a80f905c61bf447288e311ba239c3d58893234e1e84b2585bd223a00dc20080130e46075c4f8830f186a0ab42ba87510d2a607a0ebc605001e19e420e88e50f5603e44718893223a592c45488dd016a16b435686ab054212440eb9261054a115c2b984c31156095468e8a348987075c007867911ca22a420e86ab09221bf43d585bd07fa115c23f80f911c6224c26a875109ba15cc93082a50d5a035cb25821d00261c8c88e80b505c61b8c22984750d1228d4bce83ed23e622f4867445781f22394454841d001e19e40eb9261054a1ab435580d70f56592c10e80130da21bf42de8401006e238c449911d11ba469c42f80b50b5a0b8c16484570f5e1fac0e188ab08aa2ff4a5880b51731070e10e82550386075222bc9d1296249b44ed41d781f2004c39186d1083a238c449911d10be239445487ab016a003c17186fd03ae0b244d981c58cf21ab435580d72c9608742de8401006e1284429849d0a5607143a842c98a5a5bc43a841d7816a03e42b98575054a2f5405a94b117b5071633c86ad0d56035cb25821d12ba16f2009c00f0cf2107437e88e50f5616f41ff84012c9600dc07c88e3112622a446e80b50b5a0b8c26187490e96480429684cd0d2a52ac0e28b1f1632460c35580d70592075c3a4852d055a447422b801329622742164c6790d561a5400182c912bb567c40e895c88af1d2429691a70026018c4ed40138d56035c01b95f50f5e004c3f5845703aa095445541d7893a26cc0eb4b1f81f2238c44986fd083a1d24156911d11ba469c093830e9633049c20e86fd01f2238c4498749055a447446e91a7061e181605a8a84861f02d460d94b1163e30ba186c71f0aea463a093c0f9061e18141fe830d055a0a9400781270cda1a0433c857528de239c3d084750922164a302c41d01f2003c37e8605054a19e491c946e8c0b0c3c25494b10aa2107405a80f9001e1bf437186790b7a) (q (ReplayFast.packedGroup 6 0x66472a42cb811a00c2164c76d2d910aae1568c370a423072145c00f007e00f418c425585e22c0a07cd81115f9004e39c86a50025017630c8013a52a17ca007c2e30dfa003c07c805d08ae1c8425b8525002619e42b98ae52956239447188dd0f56217c4348893234e16f426f84e30e9a1d241ff80f3027e17f403184b709de210c20c41c381c6070605782b68027070407c845700261b8c99582a500ba003c37e82e3035907065b780f908ae017429284b70e42004c00786fd0dc60b8c0d682a50e960704434889309de1d24a5d84110bf259f49958d7f184d070600780f908ae017417186fd035a0a9400986e32656115c00786fd01f20174292874b173e003c33c86fd01f2115c171805d035a0a94471801323ea1ddc1d884eb0e2e1b9437181c107b628e457b89f12c9e130a0e0c00f0dfa03e422b82e300ba06b415288e3002647d41e286dd0d4a5ba43fd86e312f22ca4bb78a0f2d4e27c434f80b705360a8468e96a10ca106b625b87210a4a19e453085752956239447188e70f56217c43488930f4216f416584f309e24474b38860f0646607a0afc32f164501760af81c100265d742be805d0dba1e540b583dc82bf06b407c800f08ae070c1528a6111c6224c37e82ad04aa1c8c3a485f929760c340af80130dba2dbc5d088e5109a1ff45cf83d32cfa253c20881fb064109560d681c100ba004c12a857d15ed09560d6805d0dc64ba457b41ad801e03e422b81c3054a298446e91a711c60b8c37e81ac83fb3e6410741c3851609540e080130f12057c02e845701f21bf437181c305560cbc59781fd14390aae07c845700ba09540e080130f12070c145815f0dfa1b8c57e81fd30050a2e00981c10af64b9212ac01303821e2422b800f0dc6095497888dd234e0a2c5bb806311b22e82145c2550dfa003c07c845725e223943d588dd234e057c00986e30c121a4c60191832c960a840e8932b0516283c9368a08851709241dd910284ab115c2b9801303825d8438b81c100261e2438a857b25ca18c40af80f9001e1b941de964f1742182473d80b716dd070622b801301f21c5c36e82550d460a2c0e085730aea0a94c0b89c3138a535cb1a83bd0c09070607c82ab0e461b74009825502be115c00792f12d62239447187fd109a224c0e082c9302e0a949008b930bf20f4cb3e894f082207ec4ed83218d3e02dcb0042c9971a070600792f111ba469c47186dd0026095422b80f905c61bf40d682a5236a27bc0e042ab80ba2bd212ac2550517017422b81a701f109560af805d08ae004c07c800f0dfa1b8c3708b950c1209541dd855b26562e3457281fd11ba2e4c8d386a51485095657a8b95141a1c8c77d41c59c923c140cc8f808387071457f41a783862c9a0afc05d034e299c00986dd236a1a8c22b80f9001e1e24b9c82a514c2095446e8723234e057c52a42558f120ab41528a61061a15d447188e711261e8490085930bf2124484a86c309fa4554b3e90851cea120c53f41a7834e29c20e2c32f1661070e1978af4835b5c8424f41a7834e003c07c84570c1219cc0d681c3054a22c453041c380261b8c4f841ad834e004c0d686e312c906b60d380f9001e182402e845700260a94530830d11c6571c44992010e462bdcb9c8b06834f1bf4007867301f2182422b8ae511ca1eac2df88a90ae616b417181a70d2211548c186ab1176095410e849b21fe070a0d3c0130dba03e422b81a7054a003c57288e30ae612e402e86fd035a1e440e0c57b16d906b644995c714a64deca608321254d069e007845715ca239445488e301f2182433982e30dfa498424f415f80c6294a02ec1c50026183407c8457116a0a9400786fd0dc627bc4f8805d26562e3202ec0f908ae0a9402e80130f121b8c9958ba080bb03e400786090d3e19e41e2805d27360a9c8bd405d81f2115c15283c500260f6c34f80b70592003c304857b0cf20c7c17186fd00ba057c0d389d5035a1ab445c883f112616fc3a8821f038106b602386090d3e19e42d682a905560a2c0e0964b111e20fc3d588ab1172235c22986ab0ea246dc24a911712ee452a0d3c0b701f2003c30480130af61a7c22b86e30dba147c26a8517291a0474447883f0faa22e435584912396168a0afc45701f20a941e2801307b60b242bd831f001e1c5c17186e30dba28a4413886111ae23944b1815f0a3e135428b97172d020d2419c887505520aac7158fef07da02fc06d8f6282bf003c07c86090cf21bf4a5d87510da21b4c0af86950552223c3fb829c82bf115c00785ad05c61bf43718365103220b41dc824322d6057c14f815d28ae1fe42b384e506fe283c1fe84532c7d017622b80f9054a1a7c05b82c9001e182400982e30dfa1b8c02e80570a5a06b451487d911ae52ec3a8871f07da04e40d3815d0ace4b945cf41ad8a5a015c02e80b70c1219e44ea81c12c96223c3d587d511ae1d441f68139035907060e087e327852756304869f0b5a1c7ca5d8a5b3012235c14588a91176120435542c981f2003c304867908ae0b8c37e92f11806460c47288e305561eac42f88930b7a52342df80391452275429682c90da252ea514c7fd00261b8c14f8243143b4cac59449d5808e487a0e2c0f908ae22d415281c516d925969958a7a838b03e4009831f08ae003c17186fd0dc62754304896514c61a4c9958b6f0972) (ReplayFast.packedGroup 6 0xc0c8a38ce5176e2b040e98a1b1806049c4f68cef0606451c67285b1176e2b040e98a1b134a00f45ed4c03824e27b418191471346199c32a89a5030a2fb61418c0317d927b667786670dee34dc4f68c4102f20eb4622d7d5166931066778127228e339469b86670caa31024f6ccef1a6e049c3338655060a33944f68c41988a0a1c1308a1a93db269401e86670dee16dc2da89ed075a2cd41da8a1b022e02940184c198b6216cc11d844b0c6d2fb60938cef13461ba433386f70caa451ca838bed050630648e4814d07c60d625f6c3c317d9300e32a801b19812fb64878d36907f0a4465c412797da049c60195270dee1b844d0883f06320f040c28a1b171624ac8f98c4099a708bc1054c9d8dea199c37b86550b6e16d41418185014a05f49e3483f97da049c333865522ea2b042d88bb719de286c9c4883f11c642fa601c6f70b621b8418a8d15176d049e5f695270cce1bdc2d886550dc231fc0938315176e26845608d1901f6461c6018cd703a6286c052828698072b044d0865d0cca1bdc32a97d5076e2cd4ae88a1a824f049c1df8c02982711442794c039346343c093cbed2a4e1ba437b86e1024e0f0c145831902f6045c0c292512166300a093cc9d18fe049c5f6952719de0ef46698c13056e4efc071925101f60622609c239229e304a669d5270dd21bdc1cd95cf06a201b4ba541278b6616dc0939617024e039c5f6952719de1ba432e86650cce1bdc32a835119a634941f182b72a325742692c0e702ee57c41f14cd38cce1bdc038823907c6573c1d692a30302304e6928ac0824f549c4d1865d0caa049c3608cd3182634862ce8d889827549c37486670dee0d441aa814b037a01b467183e2824f2fb4a9389a3063e1ba432e86f70caa1b0435e844f01d2334c1aa814b28d206f4279859d0306060410981271825334e32a865d0d7a1b0422786e90b6216cc3708cd3045e05643b1863699a719742d886550b661b0435e844f01d208bca34863698833434670825b1881303e10f822319a52fb64d18bed27de53d46a24bed807e549c374865d0cca1bdc2d886550b6e2fb411881f3232e303c1a84bed9a420744a938cef134616c42db8d4506fe08d4a8a86650dea16c45db964b107e238c978856b17d93486677830b1a41351632e86550d79348637b85b10dc248ec5db4d1d8b3e522267dc6e90dc21d8a677c6e90dc217e4677876119f53456333865505022b04688cd051435343e37486f70566465c6014d05876e3442677c5f90caa268c32e86bd19de33ee2d88bb70b662ef42fe8bc299df26944d089a30bf23302671d5cf0759330632e86550d7646fc07590ca98ff16cc2db961727f1310e6608cb69833199c32a82830566465a609cd5118fe34846718d0f19f6310c09f82eb019e55322adc6650caa156a5f2c451269524ae2db85b512550fb606983ec9347268c5e08be506e2304a5f2cbc1183236344d18be50b6219942d992a9089e4b8a673c2c507660bba5f2cac1228e16c45db8be5143530ae6158ac0985b31c426d8d04980f301c6be4c2b83a633924d1c31f0dd21bdc2d885b30dc230ac3188c2d0ec62d341aa89a3175e36042b88d89174a1f3c8e749a38b6a16c4ac88d1513463366332865508e9268e2d885b30c621ba4370876308a218d411a85b52b22336410987450cca1bd42cf85990aca2edc4d18b8b174a15cc68f8cc91a9e034c0a19236986f16c42d98c3580f201dc31a41278b6616d40934c2d8b6616c461586650caa49bc227844b08e930ae5e086e90dc21d84609492b9256473a614c449268130662d885b318322eda60dca75054e286a60cc5fb1779305e3548d14982716c42d98bb7177a17ecbc54c0faba20f8a601c3e306a12ff611881f297db47cc5c54be583a6339a5edc65d0cca1bdc32a95d097ab33842dd8d4e979b199432a844708f52f16003961a96c31d8c228926e969b1ba42d885b30dc218c411787631683114431a471785d20bac7e844058e2e101259bd561163f11342594b198e860f6c53c4aa5889e13ca548c65b0cc61af253dc00f1ed64d8a53cc57b0f29296e073921494ab1134916854e94a711349084a43883218249f188e2947f0a945d64a398aae28d68ac93e8945b29a41538a0e94573e9c84a8591211928a68108fdb04b6373a50ec75b226127c62c789db8b1a422a4eac2ad0e992716316862f0101270e37f94c892df423c84384831cf125ae34d97f692cb1874b7948d98cfa28fa45ac04d00a21472458c6ed2265004e389861b002521d62768f20908725ac4b78080907303ec9a1482d80a256723cfc66d0cb61e7a40cc0e301d651323fdc16b21691f8e8e69657053d1f660a693a28c935b04878429da44214da14bc29d0c920a5a14cc69905311f561da8241079e1e9634e849e8f07469c36a926a8e970f2499447179072106a247c4552fb249e424747158882108a368c7270f051a5636687768c1b003c3b6866508ca5c02302c6eb0ac21e422d1c4b925c1159e121932f1ac642aa2adc0a708f914b63d2839289e716cc2d886368987470c0db449fa2ae127c36693f4893f1e0c3639156892b0f2ca6e4457a3ea082a20cc6750eed0a661e38e1f03fe358c14c43ff858a4e041d9870b2f310dfe11a81f286470b7412683ae8643392c7c181991e0d0c36007831b062e08cc98942f19e1a)))) (q (q (ReplayFast.packedGroup 6 0x316220dc03b0b6e16d420d4bed80ae0cac26d945097d30cac1fe8d0b18e22fb468680ef222215c45f44c3f8dd21bd461f851898d30cac1fe8c638cca195423e4c5d81ea30fe2209502987311342a3408b811603340638c3924f630fa045c0c70116318a2ffc04f19de483c63f408b811647442ff4c2b889e30aa201c00b080517fe2ff93fb1a1d2f1669787c1178a027a62bcc5524b2317261ed3a72b0d30ee21691c4980f10c48e24bf7822a1f04ab8432b9aa630a41954bcd8b6216dc67f93c119a127f6ad387a893c32fec556950493bb12b461b48858b6616dcb3441d9809a07623f8c439093a4864298432b9aa616c42da95911aa632e419545ff81a6033461d432b8bfe06c42d485ff0fe22f346a98c57187a2214a7f89fd065631846ba8ce51a26010c0a28037043a317a195c65d0caa27f435f8d5318ae30f43f885ff110a53fc02089dd13c224ac9a0843f180e0cac5e68c691aca33740a2803717ed31a63548c510906341a603c5b10b662f745ef85fb17c127f632a8d5318ae27f432e934100f21aec15f4bfb8092011c67a432b8bfe53fc2d88bfb18620cac6114b0d98d2356a195c7070bfe53fc4f78573161a359c6b88d5b19c234346038145006e08841954c93947e2e0262bc07f268130f633285b10b6e4b8c0f94c178286346a5fbc22118bd2f3606a8c568fe31fc46a94b3d97f217f45fb4acf975a0a9456747f18fe24d02047c08b011e063a4fec66525c517fe2ff89fc95c708ec89649fd93fa354a512c151037927f69a08c630fe34fec5e645ff9aa6197433286f70b6219542d985b70b6a1b842ff91430fe24d04ac88c2900fe111c4fe8a252d2a535c9278d6325c6060c0f9831b22fe349c68c8ae2944b354c4359340944719ccb5d49fd9ad2120c6af485181c25ca23f8c5b32286330c2418ca68bff354c2d988510bfe450c66145ff9aa632e46a985b32286354c2ff86650b62199c37b85b70dc2358c97187f118f20dfc0ba818319b6440469683ad13f917fe6b18d510cca1bd433386f70b6216cc60b8d5f18f21fc40ba80af030615ac69683ad144617fc59783b51449288e51183b5167917fe01a843b0196010c2fd85ff25f204d40a08c931ab235742cd8c3c9aa316cc8a18d5690a3354c4288d509ac705fc3f84d51997235aa6a7c1352fad34d60a581bc9a571ba42d885b30dc212a42cf863125521d8a615c5b10b6630aa657c42f2bc9329e65c8cc498571ae49374aad867a30aa428c851199221445564c699ae213b464b4bc7876a1df2556c4910fe2199433386f70b6216dc3708175030605fc1d68d3318fa4b8c9f685b10b6e07dc4fe8ce090a31994248842d0196010c6a9865510a233343f8817502fe31a4bc392e3178e4d024fec2ed155a0ed44fe4bc7808216c42db85b500d601fc2258449006207cc6598caf01da329c0a084d904421eb2428c6650dea05742b588510ae215d45e34c3d8a021602428c6f50cca05742b5842d0cce1bdc0d1885107620eb4591816116dd21460658089093a2144697809f033e214c3e1815d0922199c37b8c291a9e0eb465f8d35187a323c6958d3107c603840a581bd27a615ecb0c8c749a9f199432a847b0306331c9e9818518d5305e2d991429037363460b8d6a8f63052c9d140f3809a040c07947158dd21bd402680510a3116f6332865502fe11f220dc04b26a10b2e0aa844d0a99076607d918683ab03ecaa740f58b6616d438a40f38b6e16d401d82ca80071f8440d87df21fa1f0409f8035043e0bacaef811106d60d94001800d01ea03cc3918703094207540ec87b10cf6223c2de4203810a0272008c2030bba004420d4d4d8b32151a6a3c5b30b6a57226a2c04704361ea2692c15923e10026004809c9a2b09849e14d11973a074c5074d0f818e034c6284aa5845e2a92671c6e90dc22d343b049ed99c6064c0ca8c4a824f29d409383d313d933c635691810831049e0938b0296c31ba42d885b30dc22d843b04cef8b6616dc115820c99c7321c0cf8c4c93db049c2d989ed0b6616dc093821107ca33c2660c07d00fe0e0a637cc6f1901306e60d8bc0988331046614885910a10f421d8d64910b22146ba4cb9888e4d02620ccb90bba332a616c6790e0e56fc9784c2b8b6616dca7b4c199a9a16ec66d4c039886332a12ac255178527b64f68a7497db30b46854bdb8cce1bdc67149edafc22c0a4d1c23b15491fc6332865508f5049e3328655024e27b411d8bdb17da0ec42d88bb70cf226844d289ed024e33bc4d1865d0caa0dc41ba89c5158248ac15082b5143629d40e99389047e1fc25f6c9a1134a16c45db89ed024e268c5f6952906e20dd44e28ac118060ad46884c03824e2fb44f689a1134a268c1ba89c50cba19549154bed824e27b411d86650caa2f6e5528c1908e927b65ed812719de16c45db8a1b13da451c61549ed8b662ef42d88bb717b627b4093835b0dee16dc370837106da2f0c0f9831b254e0ec4be94bdb8cba199437b8655134a2684ae889ed024e0d6c67786f70b6216cc3708bb7177a2f6c1b88bc3254e235c46887ab0f3a592c4b181d107620c6a5edcb35134a049c67789a30cce19548a397d51a6e2f6c659817d17d92f6e6778b352faa34dc0939147134a268c333865517b6332c0c18bec97b733bc09381970326351c19c8c9e93db049c67785b113da) (q (ReplayFast.packedGroup 6 0x5c15e803b007e1a243cf82828be31c2cbcb45d39f7a3aac176901689a719d4bb9401b802e265200cc19d034a3b9200bc933093e2684038806f00360e140368017003200fc02080730e1624544cd85f10bf2174c4c3867f15ca175c421820b131e1b74372871f09a6251c451835506a2256409583c50f124e04156882089a71c7c01e804105860d74bd181ff1fde134c75145d39336257c4ac85f10bf2234c2e9894712c64ac4b0e45f18be226ec4ac45f1925e261c54786a300de005c00c80710fca263c4a785f104120f6c31982d72b560d4a3f2c915003201c42ec820b11461f92547c915003201c439c873d0416263c3f2c94706ba1f924ddc92f130e257e33c89152c42250e1e68914925f00fc0208c8c91471cf41ed88a2924323ac30e8737113a0cdc3b047e583fe311a2e9c7e50ba5246e80b8db904c23ef214cc915120e0a9c14c49118dca04ac1aa4299922a263c4ac894704860a6220dc41b20660bb4759490daada1bec17a923e920322a401f80412e321754338965091ff003c86b47e5807a00fc17382e91d3d174e01e803f1f920bb475a441b85ce106a24fc91511fe127c2e983bd1831174e3f2868f0ba60a9c4804903807e0104b6649018cea00ec020847f09221ac464a88b68ba71f94353849f19ba241a24fc8ff13761f9433a849f122a33442e989011205174e3f28675122a24342e98958921b1a2447f891519a21f9433a803b007e010449787a507625caa2e9c3b30f49127e3f286750d1e174c48883b504820f4424f45d391fe26ec3f286750d1e00fc0208d7b054e33444978c7f04c623944af88a90d0a59442e948ff93761f9465b88ff121a35ec1538cad1285243647f8cb713762444547890c91ff32dc4dd804119ca246c488890d11fe0b1c39483cb1a8259044904ce5928e26ec3f2868f007600fc1ea8cad2c1e0a841d8827f120d32de3f286a719ba339448349bb8dfa1c243838cb7137533963f28915054e251c656c7e50cea1a3c01d8041233632b44794cdd80da00ec01f80710d12092415e828299a31f9433a8c19076225643d2c3cf0f4924064808fb292cb1a844b247a584861e92627c3b5093d1f963f28c4e95cb19fc66e47e5932a33444a38ae519ca34a43f288dd21ba24544ac8cdf12653396384899b122a256438e8d7b079e241c9db88ef21824e0449983c118312b965728ce518320eec1d8870913362454483871d0d3a19f41ec92d699cb266c4998cef217e241c34082492a320ec46724cef8e3a245446e90a9270533969f48823147d2b963f288dd21524dfc48a47e5808222544c38ae50fca25e266fc3cf27013346668899499bb00fc02097c299a31f9466887290e1224544bc893307aa0b0c6a04cdb801e3872668ccd1001e1ca4384803d007e24544bc895907aa4edc2b990d711de0ec4b064cd1858e0f2c39487091a8225e2662d1b922e65e5a661c68f07ae4bd265cc48d27d1006e340801a951f1ca45474cb7807e010434285d6995b22a4b3386b0992b1e7464a4ca9808a353a653c7330c3a1d7a64ad0bf1265323633f85d299131a3c33a90b8990f137483f4c7fa17e1ddc1da892e85df0d7416182ee98e301149444c6f8cfe175a636d1d90c9e1aca633c19f1de9133e60c84ce98bb3d541768f7298b33ca47088eea981b19d46064c578d120a0a62acf931f49314e33a8a3098a310548ad4c4f80e601bc038806d1085242e33c867d1215312e3a1800f059e0b22624c3d1058a0eccbca4c19801e0b3c7b54bedab46120c69c4beb81be1104a9d842097d329d449ec3d114b117fe972842487db088c1f6441b85d63afa02bc08b06561bd437b85b10b6e1b846348057190e05fc0ba8183192e319c0868c8f09ba106c62580c90bfe323464f93c1191244042dd95128bff015c06580c9192a30ac646405798d2015c045817f1999015e634808b0656015c0ba817d18d6332426e85ff197603249fd8c4c8bff022c65f8c6b18d20cac1fe86f70b6216dc37093c118a232dc18d8c551899015e634808b0dea1bdc086841b18e21bd437b810d17d231a401d8057018619942d885b70dc2060c2b58beb019603245f6859f089a30649e08c2b0bfe440449e819f196124f619583fd0b662fc42ad918700a231bc028832b01de1374a28893d1a5a0bb466d4c19833e32a25f5c32b0836015c6248c5b01de1374a288c5697d331a401d832b0dea1bdc2d885b70b6a1b845f493c118a231740868c7f030644045f58c591892314c62784db05da24f4053803097d71bdc6348be918a2317463f81830dc216dc2d893c122020cac0658bed18562fac6ba8c7b19be34c46b885bb05da54025f6c19f19592fae2db8c690b624f041958c3f01ea30ac5f68c7d18da543c64084d517d52fb619583fd0b62136c5f68d5f1a5a336c60c951297db03bc5f64c7f811631c64f68ca498bb16dc2d893c106560ff4370808b0dee05d40be8cc718d632dc6268cbf0636136c62ac2ed01962b446628c2b1805314663480c30dea1bdc20d928502192fa60458be91976331c63580d701de33146a38bed19852fa663486650dea1bdc0ba856b021a106c5f48c5518b213b46284c5589d6032c0648d091a1603d42768d0697d3016c6388c51019603246848c3f17d131466288c5518ba545a638c6f500b61ba4208851917d2032462480ef17da) (ReplayFast.packedGroup 6 0x2bc24f81e91b6141fe20a92aea0ef04848cc90ea98431cb46104ffda27659b27f7c2c326793f462b98fc885e700dc01a83b305e53f2625c84e68b831c1c2e0431d829a0c72425d51f05da1fa4244c7c50009076639584150d2e115425d884b0911005e00b81d894a7005c5294fb3802e573a5edc01717b5327600b8c9c9257005c4954a55802e29524e2c0171389183600b860c905b005c41644cd802e13322e7c0170b9d1e6600b879892e7005c4b94f99802e5bd27c9c01727393e0e00b96c49ed7005cb834f55802e5b8a783c0172e053bee00b96da9dd7005cb964ee5802e5aa2239c01708e53b2600b90f29d7f005cb23416f802e05ba75ac01724593ace00b920a9d53005cb084ea3802e53aa750c0172bad3a7e00b920e9c77005c8fe4e2b802e4c1270ec01721d1384600b94d09bc7005ca414629802e18a26edc017214d374600b93589b87005c92a4d9b802e495a6c6c0172315276600b9244939b005c4e648cd802e23324ebc01723ed26be00b90a492a7005c886494d802e4632493c017230d247600b91189233005c8874031802e00c2040c017010110760b98177083a039c074928b1af623fe34086c0883b003c0bb841d11fe582c39887610ebe166c87c48ff82ee4a2c1f2441d802e003c20e89c506f2056418b87698dda1d8a20ec067037a008494586230c3a18bc31685f9078a05741ee83e511fe05ac3c481d106fe1a0c3b482a1083a24644a589af13623ec4a96964a883b10744e7894d269a247220ec06713ae254c4ec89270242115425d80b70839275e4708b591132275c448964a9b13372412d8fd49af71a8c1f24d6b8ed65d8a6b4d27b19b5359e107931b045e1d9a6b2c6f50dd61bc437194f896bb2d7420c4d638d4a082a6aec017089a47b26a9d271034a067477b41ad8e0606b202ec6a100b9272633c89c89aa31cd4bf34ae580922b924acc15712b12f160668bc4995f01246574a7b85a229ea2b3c3cd0acd22c637c88b08faf0f343eb49ef8e1a27ba6a7c7092e8127e638489f898431c24610416d812a05b249ec3d91279339e3858ce6978f19f45e34d2b889e34aa5acc69716b1350637f94c09a73003c8834005826a001253cc73b14f134b6007971e9a53003c9874d27801e4bf268dc00f2a91344e00794849a1f003ca4e4315801e0c5218dc00f06350c5e00783168e33003c38c4d0b801e5042684c6df0dc21b8c36e83088e03003c3804d078e3a5ef267ac685268d33ce340965c99df1cb48f44ce58e06573266ec00f22010cc6156833099b70f64bc04cd18e1642f265bc6592ecd32b61e096a2992b1994b0a4c8d8072557263fc00f295d311e2ba92e6807b005c228823919e500160778110800300143da809f0002002c01e4c3baa82502a60cc00f2aa12b9606a8c3a951f3eac837819d1cf1290e3ce90c1058a51e4321838c93fb0d641a881072ca5279e78e8e7503323e9a4ddcf1d033e39d24dbc1951bed26860c98f1c933715c42ba89b6932b1374077813528a1263e22f816b2b89261e033806503792606471885f0a4d093641a91732ff505b600b824d02d925e61a286fa8633003c18c495f8a024c724acd50b0379251e06d90f892870534aa0940d025204bc288945e926718848b8492f802e561248ac03313f9242e6e18dd70e8e37421b2c13f05d60d92203c3eb0856101a3d3c033018a1e9a483c1550236003ca2484490a96563c3aa95f707e60c22481c7b52b4524061b993ea9137177c44d84889047005c375875f2b9608ec9754821869e4de41a94801a89a50bc23f82830b96578a3f2c6ff0e1646b2050c26101411e7e219843b20ed1ace01a80331b35187e14982911ff9175671d8e2d051e396a054c689049602a4141431d86720c749e6800f2fd113a601b93b289c30ab451f852116a5133e27486cb09c1072613f8285039207d224fc01721e64b8a1c1c0170102483c11c87608517005c07590e9241e1d82131c67f0c4657aa039d61706a901c600b804d247901be3848573251e5992036d31f24f25a12020c02908c25e1c4f3847c807f187c35d403d807210cc95f403b8ca6198c14340178076005c48a8959007a0a2c16082cf007e0f1c4a3403d8076256401e86d3128600fa01ec35b007a005c26783b113360104383806d14862652036c49f134201c4037803d07061cf400b84cf076200ec4ac891504860104383867904c61df447188dd1126469c86e806d302e1acc4bc406d807a0d6c4cd80410e0e01bc036807100e61d34156884284c701bc036807100e6208c4c08575108500fe01e8017099e0ec401d8959122a090c0208801071900f6020803b002e127c69482630baa268448a89470e620b1c1e3803d06b6588c4c786a507ba1e4a01ec263122a005c6948947008200f401f83130762200470f45d5802e34a401d849f1342265414cc3dd1139098e01d8958808300ec4ac80170082098c984898684c7005c01f804104c651144c34263920e098c1da8299076a245400b800f130e266c33f86ff132a1ddc34982a71202239214cc0171a5200ec007803f0082261c2ea867f0c360a644ca4263802e00fc0208671288a242a01dccdb002d006e6ed8ea1052a3aa200bc03b120e245449980170bf2240c00d8263130d005e00b8995122a24cc349870b0cea00ec48383b7054e33c201dc06d00e2))) (q (ReplayFast.packedGroup 6 0x373c1018e6aa123386c6d58085232d380e02590fe8807100cac54de79bd2380c0ce819b1bcd0d9e19383669edb3db4848843121013db621d842d2111384e35384b29b6b08c411b83129b4b343c9ed4d959b2a033406a8db49b2b36940688f6c9b27364c70580c51b4936466ca8e1301a2032c6c84e139b5203147094d95819a03540638d94802310c400851b99e5e386c0cf8ef6a1af1cdc86b4e3d833238f28d6ce6b03323c5a73fc143026e39fa8d0c04b01b202027f9c0c71cd538de9ec93d71c6d276e7f9909b13b63e726c9c0cd018e364a8ccc1b903760202238c3e308e133c633a86ff19e1465e6d58e9322963bda8caca0f141a28545ac8a08a31f29a45338a6f16b2298a32bc6572439258e4b18707247146361538a72a317245c1538908a3133c1479b819f1c91461e7a18f9d03263c5a8c0c0c91c25403e193900e887f014421f80808c2318443018bbaa2f70874651516d84ba028a8b2c04f22c937366d0916d1b9945e612d80a29beb010c6fa51758192033c6c8517181de048a78fcf1f1cf545b62188ca8802b00540b8516b9e46066473d4f1f83323c7a8b2cea10062071c18d515b8b6e195437b93570631301e0248c06a2af28441538a6a97ef04f45fb4dd9851e0a4c6ec51538a1e04c2807c13f28aa0452806c1592b1933a62198ce89feb10cc1f5897e9fe7425c2c5909a92f3453c00789789fcf003c17f86fa9c13011c0218e089f773eec806821d1f893eee10f82231f753f86909831c9eff3dfc7f08225042e3fca7f0cf7f1fc2086c8074f7f8432089c1118fe69ecf3fd410b90109ec3086c1138f609b4f3d9c10c8f7e9b47368c10c8da69f830ba41768fc0a0ef19bc2b193349ed750b42034d658a163592794c2272ded3c9e16b8f6a9dd31c9c83b4edd8a524c8270cc2df1161383e7078f27033e3ba2701cedd1e5206647014df987a629626f4cdf90346065c0d08de89bf331640ca81931be525e627d897898cf386463381931bf138667968c671c31452e8c4809ca26b04fc3d651339c7e120c80f512d9b32120c6e651259cd641940d18f42a07f087c1118fbc9b1310cc000491b9c4a39247e48e548f37246c3cd8d889fb740847ed903f1f92415a741cde51d06067c740511d92ca2cba0eec1ff082a077288cc67d047e115434f9119117621fc472926b0d964d3a88cc6d50d925332887c8b924c1436e34b949e9c9b031c7264695876a090433e8695071925364a69178989f055c074892e8f0f313c2b984b9240e4df447788dd0f0e469c9cf4c4f8ae60f649be88dd234e49b45314a538ae65bec8ac928c902b090462742fb801e0bea3eac67d0fa91f8e12083b521b514d633686630af25f120eec0b70d3e47343f188150c9e5faa0edc13b09da14d202cc04b14a5002600287c50f6e1fa40ee81db00b20022886c0250179210606d953b083d179e028844515c500463f688410021099e0e385e7009e172c894894d04cd4426a2f94d2948705642a3422fa92e08bc5214c67832a319a2ebc5b10bae53b401581cb27c1441e25b872f2689440e20a88c310ce456a880c11d1ff6064c0cc8e04a1ff037404050419f0241042c8903ea1fb172ca50468d809e08bc04044c38d261a443468a7e86d7130c1b54f519e623d0c3548f50a1e7096c6e3448f882a123a878c7352ea21d7a405c67b10151dc603f807b0a8d155632086cb0ee2155222cc70b0766116275bcfcb20560bac75b488b87a2058444550ed85a607ca2d1c5a310f943a69dd8f12a1bf030405f802700ee082286bc00f06e21d82869c3db2ad5432e79093d1209142f61118c5e8c1b118c30650b387b622721bdc07506f542ae16783710631178e34c85e293ab1c0c4ea474d86ba1c8c3a64fd1a2523f4487b50a7846a08ec18c50a5912a2eda7e8c61921a53f2612c82e713f5387e12395c29b630fcc2074c2d846e08cc13f4a43928a0c541698208933f03bc68049998066033c8e2498d8b1a05142f649858766290a4bfd4412b1525c602781c71d7d25862d887130df5255e42e87850f0e22049d04945859e0c52489c1552b192416118831491fb5fcc477488f8e66186c430c7130ec1217647a88e70ae24e5a42dc57308aa01bcb5286432c0d1c96271874d021e0d6c18b45e984525b7a2e0c5e921ed139e1539674899f0bcc4c6897f1332216c4bf84cf12ee21744c984e7133e1c9496f896889cf23f42e789850b82139c447485d90c225a2273d1a712c25c844b444cf89ce25c44bf8735006e00e401a977d0afa267c8e98c2d11e223bc4c2885f0f3a25a426788350a3e49244c9485b8aea25a2273c97f0e56258420a89690e1215d425b90df10ba139a179c2f312d21c247e8885b234e018c4b045c1806e00e433c85c090c71cc43b148618e1215cc7e488632f2d203e119837a89cb12c496542f3933226342d78db112d225dc38494b112e21cac25b890512ae0bcc272893085e70bcc162880e89cb2634a5889710e1224144ab90a5104a13944a28e1f1225139600794b112e212dc4c68039006a1cdc1b893750ec2147c2fc84e510c2479c4708960a14b12dc3848039006a217c40696b509ca0bcc163851f12624dd44a24905a96225c439588fd02d63d544b09697120a1a5ca6c899ea11710548434db1876200cc01b88fd12ee38ac4ab845f07660ed449889052d4e) (q (ReplayFast.packedGroup 6 0x31343c6928f2c3205542a584491ff611fa947c76b0a823a7494a93fb25221d5c9478ffca5233a748e59290a52b58644f64f699f023bdc1938f68a52311fc0c6840f237200b4b36528fa27611fc0c682fd0df64a361f984c8a4f31d6cacd83091ffa13241bb9277804627328e5c7130d0a57ac89d94490ec1313665a8b412c3205542cc859b189a31649fd8f7fab4211fa62cd61918b131362cc859b2c56472ca174b41989a32d42c4859b0b3249dc9fd91f30d4e02bcbf18b4118ba02b418892791ff6553c0a7931d2a824f441a4802b2ac6343c0f8842908a211247d68ecb1efe3a5c944c13d18bd49e66268cb50b36166493b93fb23e61a9c05797e3168202b44f6954f029e4c74aa0802b020a558c39e8d0f08ae45fc1a845d78d0a5b1c2eb4c4d996a150c2a087310b32166c3b592792a9e4c74aa0802d020a25842078cd91a1e313293cccb50b363fec93b446b985211aa93bccb50b36062265ac6a721c22c7c65a52718ae22dfa937c45f0b01460609a813f1e0932d635390e10ee20af4b94918127f6160486786e31969460687097292301495e867847f2e1a13142249306a4ab2fc490d923fa47e40a2928cb71173627e45c052458e124d528c0d18108fd3136b0c931d272648ea41fc83f189945d60699174a47748ec0c5523f9fd2177480f523d8d5241c291dc189015e0f0a6fec6532f6d31766fe8c5ca47350bc3c952378ec244ec1844cb5996a27b28b3ca11076e2ada7a6c0e322ce01a41c14f43870601a415e4f179cd63d0c0cf8f16937726ec7a6522d81c60e0a791cfad1ea2064c8c388370d523c8a6ebd22b1e5e3bdc0d08f8e9b9f36e46eb86a91b9d48ae9158f4103363b8a915c19725913b2e7658eaa9dab166ca154ecb9daa1aa4765521f832a397a8dcc00f06061d82846d08d204a1aa484e5101a04a3aac26e901c9ebf3eb43ae94a11f023a4c1758f5ea0333eb47a881951cd5402e7a881951c7d3fee9fd89eda37227b470381991dc53f968e581889dbf1bec3b082f5245d2d0635385b30b622d0440d4cb5aa9e053c805956308a2206a4f6c195032637ea06ec0dd070526864d08fa6906f20dc79849a193423d324dbcedf220226dc7fd461f93da32d22eac61f0baa3f9480c4fad9f5a3dc2401cb251416200c5c1521d8df20d52779cef3034a385a90dd1570ae228b290ccaab15622aa41978abea42700d462f521187ba094416c97ee9d3b30a466c446188fe00a423095c09d330f0c74c8aaf15662ac46068ab688370f0c74e86a90835483e0b58580a41b061423f51978cea465a74ec90f1d3943b618b90ed06253f9614a8fe48ea359f43a892d317cd043637b86f50219482e750831681f303e45c2412d81f604b2900c06b00ce151a6fac0451be947ce03f91f2a3ff01ac033854a9ddf01240228eeea3fb01e403a854a9c6f3dfc71b84a0a3ef114431c91f380f6152a76fd1011dbd47b6a1093a50a9547a622483f32bed4786b218fd2a3a74b3cb3e96af083e00bc10451cba7f631628e1c1c71ac546f68709728a32f2bcc5788d4f15ed11e658f8478a31b2c7c23f426984ee09a28c0c9130311402e0a7900aa29301fca1e4e038472380a30fc61f0ba945060a19148a2574a2ca09914106a909e613582790cdd43fe32a86670509402e3b5812b263a1cf4a2f4fb5aa16343cb414eed8cb24c8a73fc6532efd1d4696787509cfb39fc73e427d88861092136c26d04f91d463b596af2cfa4484895474f8d1211ea363c74f0d8e1d42049c09301813a9e50c8a012f9e280a6fcd18d14310056ab1801487930f246fc4e9d9f6a402c1758ea68837106c7768e9ca0e70f6c9da4fcd95520edc5004fc38cb25b9a7bbcaaf092e2ada75cca63054e28225d8cbb117222dcc0ec8b9c9d5f10dc21890729d333a647578eb905d63f327b0c18904ea062a77ccaaf016e291274cceaf05d20b9c74c4eaf9f863abc176902c9d134fbc118826f25aa1bea6d4c0271df10e061c094131eed36566ca8da89beb01246fa4e7d9ec239f409c8e88a01f5c3499a4d9581a636526d4cd9501ae033c6d44d9d806a00dc0198d9c9fa700a4b494fc78b1e41ac0cd8f1a9ecb0e8c37d4de781be2c7a3cfc42d0f3d31666f38c589df300ac0b84be78cb62f9a410c73d1041043608689269c4716d471148bd82fa05e445e4deb808a37aa76bc0d50876317a726c03901aa3d9271bc0451df137f60698e369bd303547264c5998b237a46fe81a51dad3de60348f8298bb3de471b48bd98ba22f279fc19303363cfa73fc13d1cfd3de606b9180815702ac0404f778b6e1bea7b2c43318bd3d8e12c8a129eaf2aec2fd8ab88f7b059c01840b98f4e1ef405c4ef98092011c77c4deb808e010c6f54e85809e08ac0404c5d98ba0ba41758f56917b22f474482e71d093bc62c78ab69ddb3f1c1748fd29d1f39040cd8dee9d1b036c69a4e879c7e3cc40cf8efe9c134e8c7984d539ee238fc0cc8efe906f3dc40c98efe8c17354c72f8f8f03323c4a000d58b00021ed4305883708111ace06880c51cd5100e6c886b31c12100c73e8e8f1d123a347438139064e10cc10c954a88073d8408a87c51b46100c7b28ef11ef208648074da39dda3ddc7b180ef064e0864a2b4403907a1edc219959f0806368a7f9c0d51fe525fe219897e9ec304fc09e81351dcd369e7b08da68407) (ReplayFast.packedGroup 6 0x169a0ecc08d03b218440a7931d0e7a1e442a584491bf9184630886a703b247b2308cbb10d4e076404692e523ee364413e82730266169c2558189250a37d4671858925ca218463383f31f5608943088c5e9b2307642a24bb183b227960ac95671efd218601a80331b3d0fce78f8fa885f7033c068902083b302343b587312506198c32e81d9001e0bec94593db1a4e0b441d694191bfa0fcc0b584c88d5f4a2c69484c387ba4d4a17dc731011a4a0c32e81d90ed637f417d81eb86e207ac85542fb811a4d4c0ec83bd07b907ae17d83f307fd07660f5808d0d4e4a0c23c82b92d0e1a9c04692831bfa11240f593a50a8e0ae415083fd08f2198497284c30e62147c1d883bf25c6124407581890bae057437e87132e36076433a8bb110c2279435748619eae17ec1628b8516ea216c5cf43ffacf2501c43041eb811a4a0c0f586a708f206420f5c08d250637f4353808d250611e433086630ca64d4c1e287311b223a642a1818907360f0c14181d123c25a54a03871303d61d8424f835b07fe256a633cc671edd0ffe49b83ff122d36460468d57a85e4a0a671d1751b2511e63308653193a43848068478993b167ca1741d9965e2c8c59381d91651319e71e8efc98ab317c5f3c13d026e3a025f2c437086241e25a0c1951ced1d466338f4e8baf150c2a08f42811b2d040468179011a05542eb854b2be61d422ebcb41011a03f40aa811b0bae244c2a388bd889a11fa2ebc7310af216642a0847f08c23a744598d2702e1173648990e1231917263b5878f08d50bc61788f8888d71bec1d1933485ff0bfc11a9412811b17349fd86a7168202342eb84511daa17343e7876b0a8a47fc8f991fd2b1e47dc2c485790b3213cc9c591f50d4a1ce40be8685015e0afc2e4846b08ea44841898e7d1fb61e7c18881c5083640fc726479f9f4e3a4c77b8f9b132a3e5a235c46b25a6447c2fb45c98d0a503c2e48be708ea506483b83f913ae1bea2ebc5cd011a1a9c2eb91f32fc62d043cf85990b361f3c31a45d7815e17365a085cd011a175a2e6c08d16821a9c2e6845123ee3b548fa8191073622f42cc8544917b47dc39c86a50b661dac23f8b6125a622f25b0c47f0d0a171c80745cd811a1a9c2e68599244d17365a0808d16c217340c8847f0f3e15e45f2839b1fa659e25f2cb410f9e02343058b619daa1d46224847e8b9b02345a087cf0d0a15148f991fd0b1215e42cd85990ea2064423f847b11aa11242a5815b0c161e341cd8c951b5217341058d9d026637d46c886a71eda18d40e28cb5057e094c5f2916b044e3ca4651885316c12f966d58f5319452d86896849c917b1144966479f811a15122ebd1fd2509100e77f819b20350d0e3c68f64811b2d043e7876b0e620d0c2c485790b3616642a08543080602342eb8fd302e205f4ab9810b02122584b3c8be51d3a02b4b439465011a05c4015817d1a2607dc00a821327f618d47428e971cfa37d40be88bd121e37a462f879f1d5e415245ece93117a2d8455884dd1b452f9600f875d0eb64a3a2ebc5d70eb61d741a1840327f62d042a185410b32166c39887cf0d4e3d3431acfad22d6354c3548cb48baf0d0c2cc840327f6166c35387310a862f943ab85411e9a2d043e785791d3a1dac056868d02fa5a1c69490731cfa1624305878f074a483c23585d7294218d41098c5498bb0a9c8ca4c559bd63f6c8cb8f691c9a106a5f2cb410686100c0be8d290f9e1cc4839859b0ed61d8498c878f074a11acb4383430b321a9c15c859b1f5a100c9fd8c5d16821f3c73e85890e8a2f94b5791d3292e084c74b86a705720c447ed8ed722d52f962c482f304fa37d45f2820f04263db462f4be5836e1f847b68e3696c322f462a8ab888070d0c2a085990af21cc45a0876b08061d6c5b08e9d1f292d861a1859b0322166c5a092970f9e17161cd860a88072d043e783430b36100c94b878f0c15100e1a1859b03222d041a185792c560e6c7e9859908061c4cb3c847e88070d0c2cd81910e621d841a1962b0b362d043e78e7d0a8615042cc85790b121dac353839b1fa655cc2e28d9d235a16c437b832b1852541402b8c3716c2338c4f18c9d17ca0c6494282131aae3e9c6358f5f09ba100a6abc32b18be39342158d56a35b0d0c5a085792c560e6c2a085990e621dac7cad41908c205c22e2cc95046a005461b933504da17148948be49e2b031c0668d9886871a9c1a18e99a1c22c7a4dfc39d2359106e73081991e290d0e1a18b411f2a05f420d876b0d4e11442a389bf14861dc43ae87cf247216042b0816b28ca0f7416792d51d323ddc4878872a4734fec3054f95815e0d0a23bc5612cbd0d0e20d8b410ed61a9c2288547137e1f3c52190e10ee216042b0856328ca48e43c7970d08fe11dc3428f952cf22f940178343258948e6942860aa41f1cc43ab876b28320e8c1ed94651de358ec2644c4d9cea066478e41dd87a6077220dc77124de2d0491c808d237a1cc43b586a71d3a16042b08c4d001e1c4c3ad920f26065f8c0fc8fad211a106c74c4c4d8ee248043b09419189a056c01892430a8d106e20d8ef0a51f5064916881aa47346f43988b410ed649bc91c877103220e6c23f874f1d3a22cc1e1800f121946b617a83c2921b24343b04cb5a35a3e72626c7610df6056ca2d4a57961202dc52b4b41996a15e42cd85991682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc8e5966d0056082c0fa8be50f3d0bf60f580a9030205ec2c181d883d71cd417e80a983d605f40f58183015213ec7fd40a9873e07ac0c180a90e6a14fc29e88b51d3a4fec20d875713da02b404083250df65fa41f882cf24750ffe9fd817d13d90e7e0f5817d03d614040c18ffa864b1dbc37990a7247507ae054853d1d3a11840f592572e1a5df4ba386890a0251cc0bb83c318960f84060860a83d702a423f86571d3a1cd429f83250a0213ec1cf81eb07860fc43ab893887e352f4bf441eb801e07acbf4439f88fe51341ff4325864a05dcac1891b0a7e0c940de807702ee02a423f8657285e3a7439a84f709fa2a243c9839f077e0e5c4b094652cf24234b3e802f17e2486c105923e873f14fc19281bd015211fca26839f001e1c4c1e1954518ad0e7e0548735064a05dc27e84f70a7e06f4032958308fe195c29e84611d3a0ec43b09131058213e41e18ea107e25ddc24e89bb1e2e100c1cf925089f311fca26874f0d125b2a201c57516562e6c5b8816110b50e7e24b8b6a864b02a423f942f0e6a062419287130eae59e47e9839b0f260e762c18938864b02a474e853d08c2195c0c4847f0e6a1d141d88761283205c41de83bf07360e7461e90fd226213ec27c832508063dc2192c325073e28dc84d439f8cee28a47e39250815314f435394370a7e521c3538de701525df4280974728e60f8c30540a98d4e509c6f3853f290e062439a80a9001e1c4c2eb83bf073e0e6c36f86610c511b7e3538de70a7e521c39a86df1bfa18a63c986288dbf1c4c35394270eae1b7c6f38c5d0a7e521c856846d2cf219bc017862926a647d46b185010f3f49544f346298b062a3a2ebcda91fa60f0c0fa967917c902a63538de70a7e521c0c4873505aa325405442d598ba062439a8c3d073613ec30540a98e6a1d8429e86a7096601946f38c5d0a7e521c0c4815d07620b543b580a908fa37f431486710d121e4c3c8946b09fa0f143cf880324a215d462640a98a7e521c0c4853d0d4e317439a8de708da02a427b85010b92182a16ac53f290e06246d487350ec214f435384b300ca379c62e8583015211f4314868906fe0f0c18c90ab2a7e175c30540a99fa61cd43b09591280e11b4447842101520f0c18c90ab05aa22c2054c0a9050605c4335941897632fa449e83cd16692a2627b90cf0b052a1e5d88a890ae22a1a373c75718cd0bf68a784fb001e0c2c1e082fd0df6360c3738a3698cf519417e8ffc98bb30a4631499b933626e42b989d298ab1b74ba743ffa5c61a2414183f107fd279676989e5209130f63b7935c97cb1a247e1847c976315d42b98a96864b39f47498f811f3a3bdc7c78eef1f3600d411180d7064a10b48a64b4188a21d4c2a549e585d63f7a4d8c0d1187924e68479429204d246e7908f4f033e39e22dfd4910b7d1d467bc92d48d5f53cc96a83508c234fc41f245d787460f822e9c23108f1173675e8eb105ce3a6a2b2c13d1d6112763398677142511e687681f883b33eac7a781931e41023604681d908f215140aa827303b205fc4f28479811a1a9c0ec81552c3211e42b28179093a50842a345658d4e02340ec847925061984329873102aa50842a3847b1bfa12ac15e85d70e26346a23cc1d9011a11e40bf93fb2c3205e43a8447983b2586404692830cba198433186530e624b940aa876b0d4e11e42e6929701fa05ec142811b001e18442268e991bfa12ac48387610bf21a34357816b0ba61592357d18f18ba319a308c1d92c32055404685a70a8e114431a45cd88f20764b0c808d2506197433086530e6205543b586a70ad2063423d8dfd0b9a113425592790bfe1d5c3468ffd05fa0ef41aa93da8bff46e48e5966d005a103a23cc08d25061a9c23c45d3a43a4f6a20dcfad1ea2406480586a91681076620d814f03b257cc04681d90836053c98e873d0f225684b3f41d98836053c0ec808d0ed61a9c39892830256555c32e802d020e0414a2f8961001e59e4b3f8d91263a434c91d441b83b2106c35380af057112762a180e305720af413a82371b39106e2ff808d03b2174c24e861125ca1a9c13e93fb163e37d463391f708de16241f98fab08362f9411280391f56034c62a45ff811a07642e9849d25ca1a9c2d3943f27f618d22e9c49d03b20234972827d0ba611bc9fd8fab0836426c8438f21132a3b4a2e9c08d03b24fec24e89ed0c6a05f43ae85a71c8e1abc65a905f1eee0ba4769449d83b21a9c05782b903b203840ac80af2e52167c04692e50d4e12749598ecb27f6174c8f9854b2b26112439e967f0f21174e04692e50d4e4acc1ad8541123a02349a992e504fa37d401a85891eda423c4b790cb026a2ec410989cd231648fc4d8449d83b20384b94859f0b12023497286a71b260764070818302ea023405797290b3e4b943a287312506150417985ff27f659fc3578da31e2e25bc2c490fd0ba627341098939085a127448d8e3e927340f4829901f1f923f622e9d18b0ba624e26d1cdf50a82162476587611eda460484787131762103c10992769b3b1cc494185410bae198c74286e506aa0eb49ed4d93a3ee07649fd808d25ca09f4765908f204e364c35482232095364e01a8df51eda46045d8908e9b2311342cf9436976325bc03088618196035c71f449d92de032c74180351bea3a0c24e885323021282308d43901ca) (ReplayFast.packedGroup 6 0x9d41cb853f2c1647c428086a322aa5ce429e84d105660ad423544d183561cd413a8c852c1613dc1e18d0f07b911ae00a89ec84eb06acba380a90762137c5c341ab88d60e5c29f853d076209d426882750762172448a82750786172462583b127d2237485481ab270e2ba22e4cb610ced09d623583970a7e14f42e48275171517265c583b1134a2e9459a848d02c2294c50d44d184de1234131895b122e3fb44c5448d85660ad4040446b81522e1c1d880a908d64fa42468b3088d702a45e0439789a20e5cb05850109ee1cd464286a32e7214fc34086bd0d821d5c31794890b9201644f64397872e02a45d5439788d613443b5873513fa1a8c642960b072e13dca3297d093fb11ac26880a92eca2e1c23580a917422ddc031915916cd11ae268876b0a7e1cd40548a3913fa2e1c3518c852c161a0427b85010d7a1b043ab862f2912016423589ec94735d1c26849fd89a20ec428f8a390d461a0436084910aea27f251cc0a90762137e59885751742058425c8a3889a3137ca3984df09a22e2c1d88915922a2c92268c4d1175e137c1d8891528e62caa48ac3d121760574a3844d1922a137c34083b10a3e15d49f488e70f42134244ac6590cc21b02268c45f28e205f4650859284eb15d438484d10d065df4a38845f0a025e4c13a44d1966a0f0c50d8c4b09a22c0a13ac3e3176209d226fc91509be255c48a84df112a2d745cd4b6787624df49e5973296bb0ec49f488dd21524dfc5344895922a2d7426fcb8b07622e9428f8b6717c615cc38484b924d627e443e867910be30cc26f83fd11292d9e2ba851f16f61c244fc8a370cf20ff4852467796fe19dc5924b6187622d7465c8b2896bb0ec43c34a35946a5c824abc95716d515563bd85550ef1255e1d88b7f170215c44ab4b37a4a219f4508491d974a247450d4aa78d02188c4e284ad015a09da544d42f0d7d28f61bb8080946f12e4934972094532dfc5c0857116d6255e8c990cd0ef1245605483b10a3e24541df83bd28e62e1c5e08957147a2b7cb128aa092af4fa446e91a7174215d44ab96fb032e477a42ec5950f42217248ac0a9076228a4a38815d17822cc45d583d1122928a605483b1170e28a42b98575184528a65d084b916ee28a45d54957a40e23bc4ab4a29a9964fa24fed27327d126fe33c8a1292c7188caee89c4923b19f44fc4915a1762d2459f94b927d124365b383cd154d229e2b88bf2815302a44538638903754445d74277921a11ea06ec04b01b909d640d8e5a815302a469288a704ea12fcba3845f28e65df4981856b0a020f0c9438c4b07c2182a13ac8a701521a9c9d29421057247c42a7827725c609d41e083bf0e6a19a4330845d08fe59e438993351ffa3d82486c45d2d7d241e84d908f0b1e3eaa45ac6610ca65d5a43cc67510f122c639d8794914f1a9cc0680a891371cd429f828a911f3e8c78d81991ce1206e787819923f1200e914828f052638c231dc63b100606840d18dfa9007381c0d28ee28c77397c789819f1e8102a605488030c730cac1fe8cd88c6b0cac1fe943718c50ffebfe8faa815302a41ff814f0c6a4c54aff854f0892206c0be847e8c6b02a41ff814f0b8b11342a743ff81524c5405486a70c6a114440195612bfe18ec03d81550c721cfc1ff942f0cae06245b092850b8918d640180a9111e558423f84490a9e05540c492850c69223e0be8f22911705542a7485ba0da3c740d28e7490373c8c2808938900702a43538b36900303446c440a78d1e2d72020c0a700811e9e37c89fc8f3f30a448343f1885a0fc23ccc3c10f311d461678750845708ac15e474f819e45e2373c67912c51b7e16b8e188d2f0ce47f041db885e076a33bc5711115139e33b84e68d0f010c3d34365843e0d92314c72b2cc1180e09a91708bff1cf483945d78eba55a227cc45d2eed133e0a591f0893b08a48e1428b889a0a2a230c6871c75106e343880088071a5c44d43f3819a24521f8c0d117d90e7e3858c48873b0f047c942fd8d123baa16ac66d1d510ac62fd8c1e803338d400c8ded0336382a154c2b11f4502a6054875d0552206c3ad873505aa12fc16482fd02fa433a192d23d20c90bf622f92570e9e26fa16ac0a90eba0aa4846853f0a7a0b540c193fb015e05f4056839d0836247427e96af24a90b5615480a90eba206c3ad87350a7e14f4a17847f0cae0b543c8879309ee2874ab688a705ea0e5c71195f685ab02a43ae839d055314f435394370a7e521c054875b0eba1cd435382a90eda12fcbbe8de7284e140462e83f08553317429f948701521d6c39a86a705fa1dac6f39427073e02a43b5832513ce02a43b583250eb61d7439a853d0e8a062416a8da91fa6100c8d992e527b6358c543842121ae0f0c1298deb17e2338c91f82a9099e3eac1f98be70c06328c62f8d9f0aea3732201c76b064a1d6c3ae873509ee0fc6486860a864b1d6c29f8d51066a5fa217ec53f290e02a43ad87350d4e379c19282fd073f0c0c7fe42fd81521d6c16a82fc864b160c6c542fd8b060f8c54741eb8cea27e2054c0a902f651c4054818505fa3a7405482fd030205ec0f581d90e6a14f427b920d0cae1b9c2ff42fd8e6a02a435382fd0dc230a43b08c37030a463217ec0a9030a02a40c0817b0d4e07ac17e8de7284e076439a80a90ed607ac0c0853d09ee13f4373967d2372)) (q (ReplayFast.packedGroup 6 0xa3c7134e4b9fee404c1488e4a9dab051c09f8eba9bf337e45df4ecd8dba1b8c28b4ecb94a253f45394d71865631f4658950d1ae1140e2818fae9d7b1aa42514eb18a7e14f40404ead8816517274acfc11d2a0b9c7564e278526389a1eac3d514353a6e74d902e9d5f08d40f84ea986ba2be2752cb3306ba2ba2093c12716f13a6e75d82eb1f9d38ce7f18e3286f701dc1bd41c98d12072274cc15b0a8d19ee0e9867b04c931463958c509d2f45bc320910e8b47168c9364e83a00a53148014cd1977207fc538474d8e0a1d32662ccd114d128b638e86ff198919ce5168ba08b7f19cc2df455d8976157273bcab117120d7457943d594020f544fa4e5d854e2992726c8590945108e01784229c8f150474f4e3d956a2bdc1ae8ba289371c9c24d4e3b8cfa454271bc4a90d0211ea24dc7290935069e5be81a7172d33c657b8b7f065e2e8a643c2a714cd2c4684d8c871da51fbe00787ee91774e9470e47498dfe1d223f7ca3d0ec5177e0a6946089371c74588448187962bda209c96b22e64ec2122c7130ebd08062d786750dfe180438f841919e2239447191e71152224cb6e85df0d565b3c3a482170826126c24081470f5e22ec28287ef048609141978200912f1c243858ab08ba3225c2e84e35912e1aaa1acd66906b1100e20a84029c3312dca0f4e0b8e1649fa6fbc65908e9215e39782c71189185e21d861710ae128a6fad157175537c686b876106ee3b7a6f6c45f2a6537a681c8de91e2102e602180b89bd30c9c7ff46598cb2198435d4de78dda1d82633c6e30dd61d82192c325203530f661e8c671f19364e04282911b25377610c82231fd1376678a80c51c35032611180c92269373613482b69b23003c61b94f8914f15d445344799c2215aa23bcf7b1d220bac7ad410b821611da0fcc479060e07e25a5d0ff1fce09fa5a1c23303e12b6624b8d90896701f403a84b295972d2c2948b428a572b2c295852115b12b2e565852915a936de59383b3156536be6948fd32415368e616827f1b3b0c141c24d9384462012312c6270c4a020264acc951c1936465b5852116d9022604380891b31362607490f8987b319c61e4d83a5a64484a994a898d022a226b1c737186d3546167831699730a24014959498cf319c79f8ee0996b05040884ca19e5e386c0d18f8e992b3c940d18f7498cf065c0c98f1098bb06540c98df098af397478881991f191c0607e80308c13182438044df89be3bccb974c4d8e160b142964c4989ba3b322e9c2710ba5307660e8fcf21e6405261ecf2d03423bd24e0c9c1177d24369c7890c986f003ca4d4c1d983a36dc1308fb8983b097412c8dae96272c4c1978c1c95a31c24383870b15a130ce223844107f530a60ef8314937f19f44df4c1f9b0235e42c68ccc8abb1a3c86c855c966f2cdc5be852b172d302e7c690670b1a41aa5f9c2cf06e24dc439b9788966f14a42908b88873b15fc7158b37073a15fc5c78b2b175e2eac393868f073e2adc5d78b2b07a22e3c5c08a3f26ea2be45f6c3e1098e4f22515ca0b076a2c924f8c9f1145527a64f4909a873b15fc715839c97d319f434d88148d2b43043ce8694873b2cdc2bf839d0b0a2ebc59583d107c641325f3d375156d0e7659589d3076a28445c08a3f26062f9c2c2839c947b0de451e4be786f20ddc5b04be58dc61bac3af4be3938a1d7a5b0c4ad094e020259bcb3716c12d9e123803096c3161484d4b5d844a471259bc58513d12a9e834858d1f1d27c64f88fa10b163e722bfca390afd294e9d2929e947318d491a4a2988aa497c8b049fd956a0edc50749e99f56163484b49df8e6e49224b1c62d12c515fe2bf909a93bb18b455349d396560ecc55b49c19382302a4dcc1ef065e302a4d6caf92f9e2caa4d2d15524f61b024c1cbbf15fe0d7455e495784aa2ca457b81ef1745249623486c0923b376475282911bb9245619583fd015e318a45ec15b2391226e78d96ef1e91206e843909f0bba402233bc431086e41d231ac57524e1187e76c8dff03323c922e4c67d048214b226fc4df0336066472d44df9e1e06746fb439788a2113436142b5889222f213ac32b086e10ac6af41ab879a3342093caf106ba2aba06ec0dd0a7a06ac9a085b1076209d44dc89df0cf226b44fc812713a509d60d582750a7a4d0429f87350cca195437082b529ce0e0a15ac65d0caa1af436089dd28d1037629e81ab01ba4d04093d1cf02fa318a06ec1ab01ba0134025806513365ca426f40dd856a06ac39a86e104ea14f429f8fb3024e582c28085c901ba349430f41278356049c1d889570f0e2d7215ac1ab072e09d40d5853f0a7a0ad42e4c65d0caa2a9c35e44df98b6325c0cc8cc8856b0ad46c043979336360213ac1ab0a7a4d0433286550c6a11d20d5c4df04ea0e5ca3981aa872f15f4b0541ab8a7a14fc1cb81ab04ea19dc2e48b808cef0ec4137848d124a098c4ad89e91fda277a2e4c1ab09be1cd41e1800f18960b241608b2b1422206cad844df872e09d40d5853d0a7e0ec44c1848d166d0ad629f87350a7a266c24683c3001e226c9168681285e2a9c35d427581522eac0d5c1ab28e609d40d583970e6a349415a8c852c160e6c8aa850113d9134625c9266856b06ac1d88583056a28a42ba909a88d739c40ca8f48856b0efc1d88b8b123a2dea13ac1ab077e0ae41cb41ab8356) (q (ReplayFast.packedGroup 6 0xe42d985b7026605540ad814f18fa347c64b80ef044e31c418f8327041a33e2200c00318250c662fe8bee8603000c54a892b17e903d600b80030b6616c407a8c1f167903d618c8017199603d41804319802e000c19583fd0b6216cc2da863119b2129c61589a3154a108460f8c1708022eb41528bf9179235841f58c8d082a022c2f68cc684eb1c5400184f300a2013c02685b31afa33e46ad8b0d139d005e31c83191b0212a433286550b6616d428b85990dd2000c19583fd0dea09d426e8c8302aa57cc28e855b002d0c662d484a90656360418c8275800609d22b2c0eb089a3a7a200c5e719d6088c67643018006324a13ad78b000616c42d98ae7000616c42d98c048007199413a832b07fa18e4032806b0602000c2cf95350602000c31c859f04ea012c0268175239e266c6588c97033e316a180c30100061b84374875f1a5618e2180c275130e000a02cc32b0b620164a808c7484eb0c045ed8401000609d40ac863901d2113404086550dd2199c37b86e105161d8411a85648803000c13a81590c7203a42268081060219543338a3d119a08cc5ed84008acb0c54200c2810b550c6626a8d788603000c13a815901ba18e42cf8c3884eb493c00186390dd21b84627876281e731ec19540598656335c2dd8d368007000c37486e100b21d84615863881cb4f040c840598caa000c19583fd0cca539c48a921480af16641ff400380061bdc02b8059062e0c5419583fd0b6216dc48a855b022e07cc034892680b3000c02b832b07fa318c32a86e90cce1bdc370876129ea0a04607805902f20eb42ad890f002e32fc6558193191d016619585b11a3224dc49a8ab915622f6c487892b080232fc63a8d330c6a0c6202bc32b07fa336463180e501e6113432e85b10caa16cc0ad875d110a1af402b8377147a265c4c5899100b217eca84891680af03cc3ae832b07fa318c00186550cce451c14085650dde05e48e78057228e0c0202bc0f306560ff444286ef18c6199c32a8003228e0a042ad80171916015c37b8179075a1d7467f80390b6616d42c4853b282a09d46668c5f121e04dc64746ef81e61d7432a865d0d7a0cac1fe8cd918c611343779436860318d418046ef81e61d744428cff0b6616d42c4853b282a278413a8ccd0632320a2d5c90f1a791596333865505020cac1fe85b11a6634346be8ce117aa3d8a180c5b1156e2e9c6828a108007000c07980dd06560ff437486e11d3a318c6158761089a3a6425488a480070c0407980dd000618e42269474860303cc31c844d000603749008547029e0cac1fe8c6302fa156c08640038caa000c19583fd0cca061423e400381e616242d985b501ba505419583fd0dd216c437080030ec20c0413a89e1110a33fc6c08c8309ba2f3418cc32b0072022c94440038cba03cc2c480dd0eba3d0c00196351e86303c37b83190b1216cc2da941506560ff433285b10caa16dc4f18b4d17f65a542ad803127f603b42b28c6b1ae620fc26e8a488acb022c377832b0072317c0db842b0fbe31e43e084dd2c35000e2d58cc91a3e31f467085650116000c0db40dd8a760372377c13d028631ca079c0f319f5179e10c82171a0503ce0798f2518d203cc31c80e5239e054c6ac86e90dc21d7c8df8c1f047624bc2f380710e2a271a1c0cb2b076a2842180c32b07fa1ba437a86ef0b621b841198301070103d66be858d1ae903ce5568ca5183e2ab431c8d59032216c437486e10ebe30ac2db80f3187e300c07a8c9b122a0dfa64dc0f30cce1bdc32a831b0502243c0b58bdb138f160464d89c6994b195419583fd0cca05f423e4c0398ea33540778c8e97ff462c4cb4aad983e2ab25e6cc0318822ffa556c6391e7e35643a28ca51ae2062407291cf01160cac1fe85b317e2266c2ad810d029a2ab44978bcd1a8e0cac01c89e11a6233dc26a9224994b1d14652832a98f7135426e8c7a9e4b19540bc832b07fa199423e4d598dd21b843b185a90dd216c42d986e10ebe46fc25492a89a6335641954ca5998e31aca868ca499ab1d141958d3121c631d265ec95b076624da607cf25181e087466a4c17997a305c6634f438b6216dca7a83c106fd3cfea8e95249e5f282c8828b249e5b08d418a4cbd828e051465e4f25981e340a645c047008a322a791c27129652cf65d682a516793c7e2a2839c9e3b003c0278fd11d420c524cec98b133a17f44c849cf8bba273a279c06b00d213ca78dc6a31de93c5e59b90949e2341942c8906882bf057c5bc4f0f95e2125c57f4efd8bd20d3a77bca5f15fd3a063b691149bbb37747b34ca1994206740cb8e069bdf160ca3885848c3f3a040cc8de48127024c33743598c3e0d64706819f1dcd0d660ca81931bdd0d4e1ac83529db7417482c858b20ad380676d81991c013bd636194470d81356621584351ab13bceb9e8dec9ddf1604ae985829d9b1d0c1aa4e3384fe5e6c1424517a236108228ac7350a2a3b3428b805121e2208a713ce271c65168e2d685a29dd7086c6034ee39dae095265dcf151bb236aa41fc83f19753b86768904705d63f72401c80320363fa414a8e3e9dbf1cd4ae585189db355844ed4933926608226b6c65b1ad924ce49982109d23089c1108fbe99a717ac66945659d22050c2b24e919ef604fc74849d7a89a11ec4eb83ae9d532eb47548ab69daf1c743948b009c4f) (ReplayFast.packedGroup 6 0x31f4372845b056e05d4ba58901075a0f8a22dc4a90cb2116a159c3212f4e12a432c8e3701c61a0435d89d118f6320463f8c79056627343b38157253d31e60c1866318f205d42cd83e50756197c487904c9903038c7914c7faf4e12a432c8e3701c631ec0078c7d0dda33741904c7d8ebe391c3b04c7baf4e12a432c8e370d0211d40358023122257ac207491180d2038c4884321af4e12a432c8e3701c61a0423a85a9064201a4011967904c6244613882b686435e9c25486591c6e038c2d485430a823a1429d868108ea273474f82312bd6103c01683210e6e244490b4321af4e12a42d485430a82123432c8e370d0211d407189cd046257ac207802d1d3e319c29d85a713a25be49fd858707ca4c04867865f02f205f46da890f064131e63b38a5b0b5131d6495875b02b6152a639c4d90a6131be71883271bf531b62bd85a498d722ec919487ba65e115443d87f898d312cc0974c638a760232268c70909a131860ff900898b75dd42b1818a8ba317446a54c4da4822ab2268c4550ae61342319c6a30c65312e95290b12169310e86b928b26ea18b4a3a4c4182aa17a48554b579bde53825a3c735059118465a3857316ad182630883aa8bdf1c7430485ee982704c40828c128acf15c46364093a5de024a25ec4550d3e02dc9c88243079a05842b387d7104e20a490280d30ffa21343ed84bd053e479498f81af042e10b409b8c70987f16bc3958e1911c130ee44087a110da53c42ca8193238130e67d08f47032a39ba457c2d3115d02ae246868304920efcb188285046a02aa61bc67d0eed22ae34888aa97f724ac1be4b6797f62992125c24b16cd119e23684670cdd30be59483b5141d0c3e1878b3498570e5c78d4647896e4c8477488670c8e4a6a600c7090e0e300260fc737001e2ab4a3d4c1787662ad25ddc00f27a903e607c8bba982720e4a6183168f4f1a0c3d34bfdad1a2ff4b3d83148c4b19fc31286ba981f0ecc57446378c6e1aea602c3d1300d12062408b28980733c45944bfb94b229441978a72915f078c18a43cf879e29a2220d1bb08825724932974c8efb1c8c457406f82c21c2416283b30efa01bc46e864f2ef12fe64a1876297eb1cd46e1898c97e31a3cbf845bd8b7a2efa5f7caf703fe29a2201c72b08052f6e64c88c497ab088c9188368979b040c92d92ab22f92f2639a800f0ec60bd41644b4dabd20ffa001c0031d01024e00180928a07000c28145df8006177a59ec0031be12c560018dcc83f3000c0fc4b0f800655da586c0031fcd2b9e0018d62959f000c6c84279800609e2566c003186d11a60018468924b000c4924aad800655e2134c00304d12a960019236952b000c7da426d800609b24bcc00312f129260018da4929b000c4a6469780061a5a51bc0032211099e0018266863b000c18e4a1d80063ff24f5c0031875250e001894293c7000ca0649e1800635aa4e7c0031895271e0018a1c8593000c16449b980064cd24d1c00321a1267600195d89337000c8894997800658f24c6c0031a4d262e00195649267000caaf492f80065062183c003060d24ae001956c8613000c18449278006566a48ac0032b591ade00186b69177000ca2f48b780064e32452c00318fd222e0018d0e910b000ca33483f800651aa411c00328c902ee00180ba9043000c89d481580064512284c0030a111f7e00191308f4f000c7ae47698006448a337c0030cdd1bee00186fa8e2b1cd43f746f7916e1ac237ac3d316051bbe12192808dd30b0c1db92448dc30d747f746b9a20e45a4470415f82be2bc2333c00f03ce31ba332cb73262228220f7c1ef177d19768b98a068cab196c33186ba8c7304c4097802500ea02f2318c5b3075d083636c820c8bfb067478045ed9c8238a41938df28687000c3b583428bcf467430541ef985e2c540f78b5a8b8b4594b1c45bd961e26e45a445b7a2aa27b22dacc87141907860f081ce8b671b943b445b1888a480a2d5c3d714a1156e00187591285148e1e28ca08a2f44fc49944f388763af223cc3b31899118623c91ae886f15bc51b44218eda1182200c6b911750d9e04d8dd880b304e402c432b8dd61e9a18cc6e323d10006219800086031cdc8954275806a33a2106c72b0a450436371882281eb47d441040f38cfa205202cc21906cd005e26a898c8007000c079806b00ce01642a780f304ea016400b832b07fa266c6318175239d03ce00b80f302b2016400185c50c7103ce08680f51b0203cc4958059002e000c19583fd0cca16c432a85b30b6a2fc463181750a2e083459e8319060108361958d75190232cc6af81410f71043600b832b07fa16f207acd8101e624ac02c801700060cac1fe86f70b6216dc48a8cd918c60dfc4d1818319ba346456785711599022e0a5948680b3005c19583fd1a42336200bc00306560ff42d885b30b6e005c034804f00a213cc02c8c41199627ac621891503e5016600b80030b6216cc4ce8003002e13cc026804b193e06646304017802e000c19583fd01ea3364226888b06560ff42ad891501ea33642268c630116005c00186550b6e0834993854f0bf24d5c0ad814f22b604347d9817d1a32243c02c420d80060cac993854f0802053c6408c9f132a361492c8d5e8117332404580f5002e000c19583fd0a8a558499384eb041a02042268cd8841b0cac2008d7d086e)))) (q (q (ReplayFast.packedGroup 6 0x52c08185890b3a56ac81094e322661fc214ec7e106c60a7209dc677202204ec6dc902509b216243e488772bc240a43e280011dfe052c07082fb069a113c759868d04263fa4023952f08de40721a6c2fb00023bfc0a59011027636e481284d90b121f2443b95e120521f1401a8d17204210e463984eb29a604bc9fd8311238a377481f834918320d3440a42fb827636e43fd902103b74fec430413b8016070c3fd8f7080171f2443b87c50f6e147c81280011dfe162481085a90872052c639958909d63822000c6770ff6102c755800105f610fa000c5890ff6231c81288f52046102c755800100164074810843902a23cc409d901f02fe36e4019808707e2027c71f87b50f76012c06d92212bde21640ed82130946184c8e39028827716243fd88c7204a23d4811840b1d560004005901d0ed24b4a005d021087204ec08e84d52baa14c40058e8710e24fec6978db905f6027a000d021087204ec79884eb09da407c0bf8db905f6021c04f87bb10b24b4c251901d09aa25fc00083e9139640a221fc17f1b71102e8128911118e3cc409a80f70ff640842c481130f8a1edc47a902308724444276901f2b1236e407093fb10c210fc20548c7918e258e0b98eaa918f538c71f8963026a03bc463496382e63aac812891189b2240681188f58b36409a463c7f5106f5024ad147fb8b3a409a3fac1751b711da68118d1703863dc40a887691dfe03ec41c9137229e2b34285902683db07b44a2476983863dc40b98f3102a213ac08e813b034203dc7439027203615ec3b492ef2afe4fec01280831b72046c17d92a3013e0f843da831f28391da62ce867783863dc2323c337292d070e0e181b11aa64a5c41b460f89fa4b4a0e1c1c3204d0fce171914e83870fcc81187f507e6408c0e1850b0a22143c80f860f1d5600d433b842f00920cd43238c5e8cef03340638db927f638fa323c3f3038613ac28585110c1e3aac811944b09b24092307cd1710722b348a741c383625864323902103860fcc811864720421da4b0c860f025605347558131062238fc063819d20360d246ee86770feb16348124769886a10bc80e901f07de500a33bc035066a317a323c60f025601d4323901b032e067479892851c7d191e1f9902308721644307812b029a5864098833506923fa46ee804701aa484c755460f82063cc40ca8e3f004a03021f9c3350c1e191c813901b0f9e553c280895f1e6200b40128349032a3fa46ee8e3f008e4fec05e95731b72037c80f9021085a0fca323c60f20364f4428090268c1f065c79887cf204d0cd668b8145028604dc09e902320223bfc755883901f658641a083351a1213ec37d443f80ce01ec03e9198881704d40778ca90226084c3e287c9123210fc41e887720524074204860f244509de9fd8db884071acca9082028397162c84b406d8b0627a200bc3bf1c56102c12488c703ca516434480272356191c28d87690f7a005c03691ab015e09241df876f08ce24fc0c893e71a3a28e43b38ed1208e427484a905d20fa0ba43a38ad480db02bc0c8827700fa47c200bc3bf28b2009c8d5876f23a2057412488c7038e07940e580af0a36094c8a781730236054caa3966d026611fc248893f0ece1c6464989e90b0649bcb9384eb0a1219dc6d5806d1b7637046df80171b7919de3b38deb0cee369c7c88367194519de01980cd014634bc0368a39208a3fc433b8d4480db38f473b812700da3b2a3dec40b04920efc28d91ab118e079405787bd2d0e046caa3847f09524e9200bc3eb002d1ef61df8249118e102c0f2981903760efc12488c726c246aa323c66125c646ac1df8249118e08c407586b50579102e205851b85be058c952440b815e0efc12487f505aa45dc46391ab04621a2432392a505ae102c351851a8c8f02bc1df82490fea0b548bb88c7235608c4344816302ce102c01886b51d59146e1df82d5015e09243fa9177118e46ac11886892fba0b7c20586b525c5102e16a93a5057a046c07394e7030e102c3de439595820e54554919b11de43041f287fb16ae58cc555439595821a749bf83d9016e23cc47788f50ffa43043ed976d15560f8c121829f16ae4c0c0fd815d1ad206bc1ca8585023a0b0428d4543957a116e55887090ae65e5c46e91a724da2aba1bfc6930c0238d46a542b3936e0e6c86341c3a7f657a40c441c1875e05dca54401f83860704159801f0dd61cd43a984a9119e05d42d090cf0b0d007e0e0801f056618b4317862308b6150c05788cf233206e4026802100a23b7c28c837f13e61be466e454388b6070c0e082b309521a042d485a101c206e42c3896321f5116e0e082b309521a042a1845b21f602b44b1445b83820acc317845b015a273222dc1c303820acc317862d0a86468429d851f003e12a42c3845b136a252c4d589a70c8e26a222dc05112dd0c8602689ec83871a8cb1a81c1056618bc0e1401f803e0706159862319e5007e39b82b30c4612a434081bf03820c840268023003e013c05788cf2f0614ecac787572cf20d5423a82d7059e28741e18c5a86430704159862f095202b44ec41c1856618b431791990566019c0e0963501c212a44b1967e83830384159862f03810ace25486812f4e196471b8475056601ac011840f12221c4cafb42b38952196471b97a706420acc0c1873701c61a0435d866313a2) (q (ReplayFast.packedGroup 6 0x37940038f151fe611bc730809f932a39d2003c2e3009a37ec0388de5000a1f1441e87b70f8200d409b81b107620144733804f1c6200841888eeb1cf6027c71280f70f52085c00080e51cc2001c2dc8133080d001e0278e31042e000400e8e4900a2399c010806903e64f041298d990406001cafd875d1cdd03962e580e481ef0144733802308560c7204fc2e3009a37ec0388de5000a1f143f48035026e0144733804f1c620c4410a8d1515ca47146cc8e6b085611bc730407185c60074724804f1c620c14712809f00e236641308d150fce1ed40514071809a06c4038409f8362013478a807182f227b200ec04f009a37ec637801d027a027c0388de4813f01346fd809f02fe05e470d81931c0d027e6cc8033003a01447338067004603dc1b38123086210ac216842f1cf639847358e6f280e564471285b9013e098c25495fe824704f4027804d18de38c410c8dfb02720c44aa540f79b3204f400e804f009a31bc71882191bf604e4033831102e6381c07b8e7902461f4c3e5881f222e00048f8859d0b3639ac7378439289d04f6010806905c604f471281f104de09ec72a82e9038509be03482e3004204f471281f1003a013c0268c6f1c6208646fd813900a2399c1888d99006609c46f2860305d21f4472a826f0002033c4cc8c07085639ecaf38e6084e30b8cb5c413d809a0bac1738de51caa06040bd89ec803b01346fd80511cce019c03584eb09da39bc73c8d4d003a01346fd80511cce13b473784eb009e31bc71882190272019c0358277103a152c3a28368803b01346fd80511cce13b473784eb23fe04f413882e3009a0d6c02780230e8a1cdc1aa96b90dca37943b082eb003a389418ed4071cc109c609e8271009a37ec0288e6709da39bc275804f1c6204f413b881d00b21d148ff427780a2399c735842d009e013463788fb1bf639e42768e6f1c62086409c831115ca471470d859b12a212644a54271809a37ec0288e6709da39bc2758e6b23fe0144733804d009e0d6c6fd8e7909da39bc718821902721d1439b805906aa207416788f904e10076735804d009e37ec0288e671cf213b47378e31043204e401c801d00b22074138cae51c36166c4c3401d807201447338e6b085a01346fd835b009e0d541678c6f1c62086409c801d00460c4413b82e71c4a45343a886b310c209c46cc427780a2399c1f58039085a1be4372804f1c6208640268dfb027201a463283111caa09dc71294131d1216e443092c70f5109de17581c3ad72379209ec0511cce01346fd84ed1cde01ac03384eb1a9a39e204fc04f1c6201346fd806500d231bc04f8de52d720b8ca9c87e70f6a1d3c15e8000813f0bac038c5f50c05001e2278213085e001c10b8e49000203ac0388dfb09da26f422780eb00e237ec07791110b1224fa003c42f1c3604f41b38033062208648e287a90f8a34bc0e184db1cc209dc71282eb196a001c04f4277846a172ca03802f2836328a0e1c31106ce386c09e8033178a1ea2099c4dd1ce9045635a8b1481b70bb40024001826600040e18f7104ee045474380db144909de0e18f71022a04cc74382771d56070c7b8811502663cc474380db00025ca4812902327a61f1493d87b72b124082099d027204a04cc18e901f03863dc408a8eff000205cc7558335204210b41a38e3f2b06408c27684d90b1644421a3d025063a407c0e18f71022a3bfc0b98eab02ea36e44ca901d02ee405c09a81330002345c0d288372b46406c26c87b520461f0cb9493151166044468082e320220dec3ad892a866b070c7b881751b7205dc80b81731d564094099831d203e045477f8045000257a468e8d891c7e408c80880c5085e13b426c899f226a14cc3df835f0f96180a099c1c302663dc218ec1c31ee204cc0e18f710fea40940e18f7129c638fc0b98eab066a136481184fd06390cd60e18f71022a3bfc09a8836863b070c7b88001201a440217dc1552a7e555c960897883b70554b0c883901f6453c89b84fb159904ee2228cd30bd6108a099c1151dfe03dc07789631e61045608a8eab006a052c0008d171d1a0c4471f813b1a6a5694a4380c301c20c748108db9202204fc0ed8f3124b60d24ad18ddd0f6a04cc7949023205220fcab041db80023a3469a8e3f01c236e448181151d56345c09d80012b4a0c74808813f1a6a052ca43902101863a3418880350f863ca4aa994052da640a47de82e32202172caa2413b80023a3471f81db2036052c92d813a83b7406c0a5800103b61ec4a43817502ee0bec19a974717610cd6812800114710bee16b944d074d076e80d813b83463cc208ac00102e63cc408a8e8d1c7e060480b813b20360e240ed834705ae3fa414a8a5883b703ec986413b868a20e2099c0c500663554ad141159a2e03ec0a5811b001e2454813400b968a2e92000c0011dfe002c08a902302823aac07d8147202204cc68b811b001e250c8134115801623d419a8f70801719dc48080011dfe002c755851f0ed25862005c677204e000477f8115029a409426c80350b12345c2ce8943204210e409d8f3127a603c4aa187c1001613ac6dc94d3025e00ac19e8fe9008e076c3d68d45042a40a46858fbc82771674810902509b20d3417d4115a04a1364808813b27a63cc408a8676869b538c4304115822a0ba40bb901685f7000477f87b109d6) (ReplayFast.packedGroup 6 0x108e0038a7a8817001c6f14407800e376a1f8c007238d0bae0038dd08597001c6e14271800e363211ac007139908be00388cc82df001c4d7416d800e254a018c0070061020600380808267001c266899a812b0ef400382d1001e1a8c3b58133012a529439d87df05fa5a340b689dd0ebd05b600382d102660254ae986a30e76003c6e8876b05fa5a34a528509272a0fc4b3d85f7045e59f2099c0070d464e54168800f0d021dacb1a86bd0d82113c256816f0266529439d8d9b13c23744284866f124a119c260899d1b1a3bb4333816d1e3a0c542fb912682db001c11d931315c60642099c0070d4658d434086bd0d82113c256816f0266468c64291f5275a236c3759431046a556c27c816d1ddd04ce35196350d021af4360844f095a05bc1689395001e1dac09986fb0f1a09c411a823b262627a46494235800e0b4418b8315046a04645b0427184e20b2c18b4133800e1a8cb1a86eb026646d20b7c00705a2003c3b587312c1626343f787df0267376c2c04095800e025400f87312c1626346ed8132812b001c16886a3272a1a0404a94592c6e0eb428b968d17fa19b4b3d82eb062a08c415b8b6129ce566435d4095800e0254168800f0d021a8c3b583a502de19bc22e83f10e72442c49784c887e3001c3b586a30d020e94337845d133a0b449ca82fd000e1a04b46967b062e0c5407e823100620adc5b081e700f218da04ac2d10d464e5444e8c8525da47d49d688db29de1bac04a800717fa5a3495a967b084a0c5c27c870084031a4410043e9a12e21d484343959cee15cc71e404ba0ca120c831400792ce245c02580b7000d0da605b83d30bd90d9e242965a86bf0f448d2434d8d0a5c321a3c6912f910cd639685e2864312fc3b6873512c10c760c697a903210bde15c8c1b00010bae30c96ae85cf138456542cd801e3a8437d427b804e3a8451e8c2884ef2acc57a835d172d09c68a4959284df1c44b7f42638d46266a10ac69d0da1036e10a8c45027a0ecc06d8b310d46243c341876d2e8e02bc98184a72e2a024c6db8d8314b22c8c4e980b7164a15d42908e632dda105488e854481b708546228cbd121e0ec435380db04c6091c7724263815e4c0c25591a926c253a210ac90f027a0ecc9818b230efe0f8c52c927b127a4b62101cc59031504f609e80e5156a080c560821513a615e4c0b91a30e7a0f7210ac13d04062b043518aaf121e1a0c0728ab50eda24dcba396410842024c55992d3148a2ae405b8ab1035a15d455f8e6312ca105455d4203955e039455a890f0efe080c1ca8a44840704f40728ab52e2a243a09ec0e5156a2aac49b890f07622af433a813d2faa1a3c44b8aaf07a2469447987ab11525904057930307fa124435882a119ea09fc9318ab8838724ac3b1413d827a2acc0729747156904f609e89d3157a2ac46068aae827b039455a85792c865d1c9728aaf1566109c8458aba81cb2abc5558455027a2acc0e18ac10a861e244e9857123b2291443f88830ffa21343ee91eb01c9072641c818e83872aac1e8869b2fe22ac209ec45509762aac4988935121e094c0b094df10fe220c3fe884d0fba116c5228243079a1a7c05b887b0fae4c7c40491e4827309f4a18875e82671604b054123816e1a7c997951b053d03960b08243079a1f5c34f931f016e4cbc8f293771182034c216829f035e0b3410b8137126231c206dd3032c82111c0579427127633d40e440a1869625e4b0c40898286034c85e4071ace60f82035ce3d06fa3e02034cf111f1d019e7c7921f1e8101966fc800080a3062cac0818e809f03745e4404d98d6141c98e40238afa0232010c00f0e621dac44e960b07ba0dc416790d726ea18b441f87df06aa31042a3401d82064c3200ac5a90b4e1f7cac74007803a00540038e55009a27b4305839b12b5007600e8e4900ca43e40288e67000e39540bb8e07009a37ec0c08de51cea39e42c4859d0b3639ac737842d09da550a00ac387000e395400e8e49009a019c032806900d63194010817b02ee379473a83ff0c1600542b0802312920cec4958acd070a1d6c42184d91cdd008e18f83dc804301447338e07009a37ec1908e7902c2261c4be859b296a39bc2768974800f008c00383b5015e2422003c0071c36008c0bf8de5009a37ec01082e3000a1f1c4198e7502ea0144733806500d20ee412989951cc211bc4ad92a32f4a35b45ff80008043001c70d802302fe37940278e31009a37ec010884b01b500860038e1b004605fc6f2801d1c9200841298b431c4a0bb449b4023800e386c01181731c0e02246cc801d1c92013c718807105c60c140508e2480e35ae4011cd99003a39240288e67009e38c40268dfb00ce00846f280e51c4a01c401195e71cf6177440796c31321008e011806b081e37940268dfb05c600143e2888d009e38c40728e25003a392417b8135000e386c1d880511cce01a418885b926d6172c73d821b0bba10c44cc8615000203de35392c280e301c473040e584c2212a04fcf6b0225001e1d881b1000e027cb5c8190813f001c04f80db9c4a01a401080af03e1027e003804d1bf604dc0288e67009e38c401b8215013e398407296b91bca036c3e2846f15ca39aa072c04f1c62001c0268dfb1b32098442581c2813f01c46f280072d7101c60268dfb00a2027c733400780a2399c0268dfb00e2))) (q (ReplayFast.packedGroup 6 0x21e0388f3b010e003481a80550296088c113825704ce405c8308105089e415a038c00d206a01543d887cf02e613ac28790591daa3b0482981751b92538c72a905d010a031426c80710116416482b8edb038e1fc2038d059085e01247608035206a3b542c4859d0a0a415c1338104801b015469f89430dca01c4006904e80e31a5c9e883391e0656942bd8070801b03ec72a800d03463cea006c0fb1caa0c4402a8d3f1286003c0a587b1003a1f3c0b981750a1e0c7c19e90591d8241746e490531ff2050426c842f001a084c10d83850eb24182006c0c50d0e1eb43f6800d28c5041682897551fe903ee02a94e31a7e250c36e814b2a824fecabf818f004a0c2202acf8900aa03ec12f905881f711bc3e7818a80ab3e2407d8409020a414c07d8f8906ce40d40a1829d20b207c420f92d319724fecb0c90512eaa415c6e481b700aa200220fc10520a60a7482c81f11f1203ec1b383112c3206da14ec10520a6110c07d94172a9d04167c48d3f0092107c0a787cf1e7611bc7608035053a40d40ca81972a9e257caa08e55209e00ac0128105063e0d2c37d91d1000202241f6843110e6342c830429d883e1f3c79d8f8901f60a72237c0fb2c31107e07d961920b210bc7c4804901f60d9c0db84098fb20a7479d43f7a7a6417214ec19727a2413a0dbcec1006a3e2482c8145036e5d5462f8267a06a087c13341b79f1200d40a28c5f206a3e240a281b7053a2fda133c2671fa903ee07d850120b2143c8298f8906ce097c7609059085e3e240a284eb119a41721b3c0cd018e10246e440fb829203ec2858d3f02520abe407914e84bf163482e4257829203ec69f8219044e087c7fc90611faa30644f541f18872040405cd40320ad004672a83111f1240d40008d3f1a76026c0ce904f032a0bc482f8f3b0206553c82c846f1ff20a446c982530f36120c18f834b0022414cad5850f00f602e403e841e817300bc1fb8acf03e100466c9825f04ae0a4401982230286034c217873f0d0e0abc05c914d0a520044930848706cd120e081954f20b200cc18882231f12050c069925b22a601f403a9053085e1cfc15785891c26494a237c1032a9e41647c48001033a413c019822301a60d248a99053195e240a204d3fb1ca90fbe18f8327292e3fe2133d0351a7e086411182271ff2405c1339060863304d402281d1045e00040ba821d1b921e6c0678ca2806f00dc224833f1f120fbc69f8045063205542a5874503263cec07e879f023640d4171821f22810e8e70182f086333b04224833f1f1204dc02281d107de34fc1ab815b2b1e152c83083190eaa1d6c27495f70df61f140cd8193000a413c79d82e318ea0e8c71143579d82074481a887306ae12221f7c0d5019a415c2378dc8867f166c52141c78906538c72a4101885e10d482983ef20a103b60e38c191a7e040407690352bf2413c19f892f11763cec0d08f0c867f0cfc2e04101983208c469f8101280103b601e9059028e0d6c21a80ed004a00b40e383fd04623b04368975503ea16e4a1a840880c30354216806127f6120c72a48db9362501239fc049085e0222133d407005a099a399c7330e7e152a337c5470e6a153a2f5c83903210fd61f785e508da565c2f581cd07ea19ba466ccfd18e5231e64a8197033a37fa3f5c68f150908364c68acd07c107760ee8121082a0832245cda11b3206646d54347892e0d1c320848a8daf0f3422a81610fd61b5436486cf0dae24a2460c3d101e522ae22a88aa80df15cc03748b78ade476a446d45905a258dc5fe434f869e4b041a8487b8d4e0ae400088759cba282a1d5c24f02ce0eaa003c4bf2c12001a438d775125e062a3e9c52116491dfe3e9807d0efd15562b88554881b141c87d970d081a02b404048618ae651b242cc3871761212e25b85af0e56440a421c2471ef920fe0148025014a102a41ec337128920ceb4c818c90430b5c45b8355038e09c21a0c2cf001e58645568341062d20561b681e91289203e3a18acc85cf162417348099042046a3fdce6b2772232494b9186807f1a84257803e871f058416283b3071e537a30ec9650e6618740078ca70ec213f43b890e106f220b23decd6d0f8e2a4230cc6190f791fd626d8ef48fdf0ae400047e98cc6196c3f3c0df01751f862a289da859b2084b854007800e0b3213dc00704f51ef600387bc802f001c00b424b800e092a3eec00717e9189600386248157001c0554565800e159238ac0070e291f4e00387ee8f8f001c62747c1800e3c7a3dac00713ad1ea60038eb08803001c2004461800e11823ccc0071b5d1dfe0038be28ed3001c51e439d800e0e723a8c00716c11d3e00389dc891b001c2464701800e598a368c00724151af6003922c8d77001c8cc46b5800e2532086c0070219127e003849e8d67001c6ae403d800e00f21c1c00707050a2e003828a8d23001c5714677800e2952333c007138918de0038ee48c1b001c3064619800e1e622e7c0070b9d17d600389728bdb001c9c245e3800e3e622e5c0071f05150e0038cb68a67001c7934531800e3d5228bc0071e0d14260038efa85fb001c17e4473800e11ca283c0071d9113e60038cac89c3001c75f44db800e3ad216ac00705a913360038ea28933001c7504485800e3a7a210c0070841119e003955488b7001c715444f800e387221fc0071c21) (q (ReplayFast.packedGroup 6 0x32618f898281871c1417740b9878220fa04fc44b0b85023e33587e881130bf400b407185b600ac081835280bf3bccb87405b82a6368a02cc98d1491015676882e9208d012601e844f0b41011674a8eb680731adc115403782aa5682019c73501ba1d8a008c4510d190036019805b0066003478680111caa03140cf80371b910046a7193fb0022063a019c033001a0bc402a80331caa003478680111d8203bc09a8113033e1f1479d87b72b4601c2019d27b006600e476d4033807241640088ec10066012401c9059001a3c340088ec101de04d469f9111022610e421a843d085e04043df905720a24184829846d0f961794301831f07ea3fe419390350fce1f1c1784033807241640068f0d00223b040778135008a13ac276905300aa044c3e280592a5e00ca02cc00d1e1a004476080ef026a015408987c910ee1f1442a803920b213b4829905f09d6017c29b80591f12022481a9769043204ec7fc408980be084c0449061044a184c80b93e70b3a128c82b408982ae003478680111d8203bc09a84451082119c04740598362003478682f103264a5c79d40558072416400880548073018401c8f8906ce16240068f0d00223b0409a8035008a0bc40c9819b1e76413c02c928720ae0004044809f217a12848e2903510a61f1400282e30bae13cc830409f80723e240068f0d03263cec02c905720be10b421990530c1e4142044c217044608747fc90350c8e3f5201cc03900c101c60ba8dc880c301840068f0d00223b04077813500e20224a718175011f395441b8dc8811301c4006929705e101c60068f0d1e7602240c98f8880c30034008806105e201c406c819080e300347868f8905e2064c9428f3a80c3417c03080c32e5101860088ec120ba13748288449148613ac0ac854f00c2415c0068f0d01de04d401a949920a610b4047860318e21f440388266811f018482b949920a610b40088ec120ba13748288449148613dc0ac866f0a9e00347868089011e3f5418c8356811f0c7c69f808f0eba1d6c1198307245d023e0068f0d07de40d2044c15900220142038c00d1e1a00447608135006a0114117875d0002418406b843b16b9018603080111a3a062a030cd1d00b357a400682f08073166c82f4011802205cc79d800d1e1a067c9dc8e54806f05d479d4033a5a64142008c00d1e1a3e24047801120b200347868f89026e011407e905d0b1a05e46e48033019a0bc4af4928720ae000421c8089206a51247ea879b22f500467c4800d1e1a023c01c90510892417c008859920ae3e241b38155001a3c3409b80451a7e05e407e88b31b920c7401982e300c21e7c2a5903504ce1d14573803716821ccca4a906121ee10ec7fc87af103e016201bc44902aa152c007800d1e1a34fc5528b0d27fe3f54829842d006d018682f80fd001a13fc2bb898d30020bc201ccf89001a3c3405c905f0022166482b843300723e241b38589001a3c3409b80451a7e37240c6831d01fa003c17892870002022481a82f9002a5124830879b044a328a008c011170228fc0aa905f001a3c347c48137008a34fc04f905701aa018437186eb09ee151c489842908861144828905320c21d8401c83eb00e23f5411092bd2df901860088b81147e34fc0309035124e1d5418440619f12027c82b8011170228fc0aa800d1e1a04dc02280c90cde1d4c03c8449088641848289053044e00e403082f1250a0632064c09f20ae00445c08a3f02aa00347868f89026e011469f80c90a8e244c221845120a2414c8308aa50072089c0078061063903267c4809f20ae03540088b81147e055482f800d1e1a04dc0228d3f09fa14f40c990531e7610b40bc8dc9063a00cc00790bd154a0e8c80b409f80222e0451f82a502aa417c0068f0d1f1204dc69f844d0a8e19bc27b80c9206a027c0aa82e3001e2c341458001207e034c1b5401182aa417c7c48d3f20ba163c82b844d0a8e19bc2a784f7002203264938308802305547c4905d0b1e415c226866f0a9e03246e4818d063a57a4007828b002103260068f0d1f1202e60bc808e813f59b407e808f83263cea043c7a90e6a315428e8a1d098209ec1654071924e512202dc3671f1101560248ec080a71d6c4f1804c8093136482e400da0be0154006903500e23cec029859b0a020754aa78ec1027e526482980492ab2415c043805b10a23722043d0350432088c113821f04ce3fe480b90611faa03b4828405b84ea4034828405380aa021c0298dc901a2016a029c087011e014c829408f80aa052c9fd95ab1caa00b406580b880a7014c8288055001a40d4038817f1e763b0482c905d028e1ee202dc05b20ad014e02a800d206a01c4043817f1e763b04078905920ba1364029901727a61f2443b814b00b6415c76d80cb2bc23954830844b1c05016e2ce808a80a73b04029805b01923954047957e810f416402a80871b9205fc82e8ec109b201c479d8ec101e2003481a8147020a414c024842f0f5a088c10f8267202e3f5482885d30b72027a082c0711e7603c402a80e1001a40d40a3814b27f607c418887ad0426089c48c9060810f003481a9059028e01c479d80550296021c829850f2b5658640168ec12806415c46d92d32ea9021e0388f3b0066003481a9059028e01540a595411a7e01242178087238a1f1407d83f71d8103eeb0c82af1071) (ReplayFast.packedGroup 6 0x469c13394f10a5a2c5c1209641140111b61d993e911c6217c38885750a4e0ff446e90dd234e0b141c695b10c9e280445b9641162d099e2ba826688cf0ecc9f488e30aea148416284b70e2235bc462427ba43215d41d993e911c612dc27585890a8a148413d4267832e4ea20f6c5731385042e13385cc819b34b40078685019a54dc0f640fd831a064408580fc85670acc26f444f88aa4cec47288dd0f0638ea146d27b277216a2130c16b2d2d096e2b8979711ca22a44268675092e533414686d5299d096612d82611b6609646d6426184c209747db425b9f96404c12d8dc48397426c0e5908e887322ecaba44358e3e27521abc2b906ad10ce5898b5484af0bd42d9424f84ae093a218c16b0cbd10be3768755062d10b625b870d10ad019615c8064878f2c8c53183c715e110ae2408ba483e31a84040862103e110a63ab8932883f1cdc3b6800f139e3134a3d440d801e248401042058ae2058410288dd2f2e1b2c36693730aad102630592971bad0d7e8f588f706be2dc2202cb3721250fee156856f147509464ac9048843305a42b0821904a106660cc8ee71c1a06947ba43f7a3fa16a210bc21720fa312483d43f58b4e168444a865902b201221f7c2b90ce600021f5d3a32c320622061c893101a5874b3780c2874708ecac94379847630ac95941c38e6e070a1bbd4c50b5104be097813100f600b4015820901e10dbe1e68415016e395a122c6eb265500ee9b0803a839309140e4436b88560fac202436782be2daa1abc0cb00010b263a182c886870b1438288c4862b0b4cb1c81e3062a08b45dd434196fa2db46a78b8c867b2c945bf86d716d50c9e6a78b228633389c7254203ad3a080a189c663093a54c414142fd877a05cc17c42fb992a231c79981951c81066674781990bf90be6168830c85e321d45c342ef9a2611ca176ccd115fd0b6e27d880e854b003c17a86fa84e305ec1ce425787b21bd2127c5ab14e9087e054854481fb03f418441f3816e2cfa0efc9cf0681038e24b80ab816e04fa043c31504762eea00ac015010e077a047c07f00ee429c036c0810d223cb200ac06d072e021c16880570d86003c3b7808f062e056c00a95fe811f0554aff81550a961f7c2d3408780ae01b447f805700da35b489c808726ea35ea043c0571ada44e416883ad0d461b0c316862f2e4a1dbc3ae8d29062a046405582fb010d01b6036808f02321d3c04a808f00ae195486b82da811f077c02b82d1001e1dbc04780e30fbe241c64940e3811e15140ef408f81c6059c16881df0ede003c02b85a70fbe01b407180fd043e00bc04784070991023e0ef82d10ede003c02b85a70fbe038c14e81f322720d0c047421f85a20a740f991390ede003c3ef80fd0062087c23182710686161a10fc2d100ae1dbc00787df006e05548fe821e83e70b443b7800f0fbe47f4bd240e385a20a741d697a501c606320efc057029316a44f88c9280db0b4418d8c810321015e0a4809500da015c12b84a901d2521c87c824e829301b404a808f88b6161a036c095054a0b4404783ad029207cc02b800f0ede203c4d181cf00da077c176406d89b6521c0368c92839f1dbc40782d1075a44e441e81cf05db059c16542a585b6023e007853307ca05243a8933705a2023c0a6c173029a34e2047d3370292003c299925b011e182a0a6c233062d05260a4808f054a093c0ab814d0c150a960a4800f0a660f920a4c07500fa0b44007876f22720eb40a482a507ca0a2c3a1883d1a5220842f481790d6e51f4b9d9128854b0b4403e807502920a9416dc3e52271052616883ad22723c0c0a48d2883e707cc157c379049f046469441f38ea218bc02b83770ecd021e5f981f307ca53ba02bc2d1001e1dbc02b83170636056c2b2823309b6021c94587550eba1bec5489139075a35ec1f292830c0a08a63ef8580810f0b4402b831702b60c6c119867680af0554043867705a205541278057152208ec796405782aa021c2268057055e152a02bc2d1075a57a43b7913905f605cc114807702aa021c22683e5054a015c2a642af8f12153a152c28b1d9908a611682290629093e14e86b2810f1dbc16881db001e093c0aa844d054a4a8c0b382af1316140c2568086855f113400f8546854b11341d284a90549093e0aa844d05a2003c976913929de093c3ee82af0a8e12c41c1866715210abe3aa8753062a03ac54842a582aa153c28b8546853b08dc482429185224022075c0eb29650a2e1b6836f01010a1e33386c280cf148c033427b8e4235bc97d427591c623c485b42678e2e3f14176903080ab0154006425fa0b63b3c174904284af16941ce4245803a17aa115c1532d59088e189831b059e564a110c681089211446fb421facfe17b210bc21720f9087649583e484371a0c143421985b21bea10bc4d92f59084e39488fd21d5012e0258e5e83e31234bcf41d591ce1c842948c3a838f09041da816121de159c1c988810d9a239c5e341b782c24ec487788dd234e159a0a1c1730ad5050625b84ef09b2135476392d31d8904fe847927b1cf104ee33a86d6826f1cc412241138472139446782b70d7602bc22597fe820b0b1413741018786243c00640f18bee272c2f940ef81d2347408640ed801e24ac6a840d9898a0fea06bc6e51bcd034e007877e800f1db400340cd8d0a1032065c5b51729))))) (q (q (q (ReplayFast.packedGroup 6 0x179c033446d85fa4d92219cbb916ee18a45d043ad88660eb40a8873d0e621cec8ce92970c1611b42bc885b05fa0e52236c73b075a1cf48ce92970c1605dc8eb4433875a1cf4398873b233a4a5c305840105fa0df2200d03b1c92069478243ad8e7a1cec37681dd0707019c9dd863a82a30544061873d0e722be45d48a6b011e2dc21bfcaf70ae211b20b7c16b02dd0cb62ba8b7e85ff0ef400a41518e621cec37581510ae215d440341518a8a3c5a061c0c302a21cec5c741518e76299c39d873d05fe1e343b5878b0e720544506832d0d06024c3d390a106fe4024b1a838312de10045c980b71cce177473d438397a207fc583437fa19243d4bd5432d8e761cc439c873d02a228341968af517262e5c5ca86750ba20a848d5432d8e76299a17fc1510e7a1cec376825903ba0bfc4fb92d9143d0bfe39e87310e764bb41be82772075096653383d315e907769779297075d0546061873d0e721cc439d8b8f15ea2e4c5cb8a67047e0f4c7458b950d4605441de801500ae06ec0dc82fd0c4a4a8c4468d6c82a32e5c57a827715660b0c370832d19de17e4150957b1721030e39d8a670e7605445068731172e1bfc39c8b930e7a2bd436e835703ba0ec461b88e511c6479cb148b910cfe030c1de8ab283bb1cec398815106ae28342c4873d0dda00340ee83b70cb62acc1d682fd002907763518a0d001a0edc5598057002a602c36041518e761cc45cb873917261cf457a871b0dda092453381ff02a22e5434183bf25fe1e340fe900882a3180433a8d4b06fe07fc8f38d4111ae162c3a440ff939e222c2c240d197ce2eb2047c1ff0d32077202cc0e7286500deb1b92ed077a107400a4011802206ec870401182fe5ca401b82350a8205440c080110dc61bc437c86eb10121da40478c6680235ca4b0c8181006e08d42a0859b02a2034437286f30dda03fc1c18aa510120c24008862b05fe0164573820d131a2d2c32f82591bd22802068d7290b3600dc0b9818101a2327494140d18b36167c2c48433211e37546c58f4f01a2208cac3909f0f7610ec7264433803e166c2cf843307c61dbc6258823057224e2219c3a903c100de0bf97290b3e00da215c2d7075100de01b847e882f116c06d43e78ae2071a109c2e30af252c4109865f08660f9c1338aef275e048443788170ef90f9e1338b68842715e41f394b1042652c424d85790cbe0f9c3c288f111de224c3ce8985217e29642158a0516724c0c05b841688573a94b3842138cbe11f424d8a5915da2d4c45693830586048425b88f11dd2084c6a18c91107210aa23ec49b0e2249f223cc45102b60202239c7590599085e10b8b8088df1d8c3e3875e88db29445788af722322802232cddf0b223782181c3812ea90a96013802b0b8903f63b6970901fa0c0c1528561031110ae26c84d7099631dc462434588fe11cc6d8432d8d321cb419643238abe1832185cb270fa62caa16cc0cf1a45062e16c84e082df05bc1918461075e118c23282df006101460c5815700a10be641c818a85df4fec8aa8e7e83c32ec483740fb86e203ec1e08d5081f703ec1858c4281f70dc41e0894481930b64b704099813203242bd92e50e76434c0dc842a81330f7406493b90af64b9439d85a10ee60d241a281e105f20f7439d857b25ca03242d0877306720d1407493b92f5e198433186530f121dac75982ef08da026426080fa85df05d40a684811cfe040204cc1b908da05fc8a780992d2a01b4177446d9aa2063c220c0af0201078639d857b25ca16843b997af0cc2198c32981770306026417c8eb308fa450c28982cb03c236c217cc4a50b4103263c4846d2e8e06c4220846f08da14ec2bd87892c5a2bfc23c817f05f20df4064904889030ae4073803a88f33274bd7446faf5e060c64e446dae8e167cbd786610f1215ec971887b07de15cc84d444196622e845bb87d714e110ae22085a0813b021406287b301390e364649297187909be2848a6884cf486425b871104de1c84133827b858a23c447788c50f3a2192133c27b04aa09bc90c83b304ce324c390832f04f60e3421584b71c161914ada442b8c7a19f433a8a010f025c544e0438d84f609bc3909219058a0ecc25b8711071a18fc87288c511c61de42b9842a871b09ec137872124320b141d984b728f2382c46e864d21ba0e342158b6504a909ee137832f0a4a1c841338c9324320b141d984b709d611b4a3c8e0b04f623743268d7721ba11e41c6859b263a05741e28dd688db48642758711096e099c649826f0e421494197846d07660b1431f88c51186238c4688779072a59c2236c2c5076615e413d90e5078a119e3cb87950cc25ec213dd2e5058a0ecca3c8e0b11ba19342d78d7721ba0e3404683c523462c6a137c2671926486416283b3096e1c44137827b0af24b94233872f08da382c2d780f888db19d4872971d177d119e25b84eb163a16bc3958e0b0cea4cc45df427b876609ec58b857326fa23748d38063161509ee5d1872f058a0ecc922426fa4320b141d984b70e2209bc5908727180a1b6a137d21908b20952133d219076612dc38884eb0b1214842ba93e90a8a238c13d82671ade215a133c3b327d2238c46e91a7058a09bc38884eb163a119c24d8b210d4a11b413386410cf219f445b8afb1402108458b4267a7d2239c3d0857511c6217c29383fd11ba) (ReplayFast.packedGroup 6 0xd60ba93fb0c75008e0ac91f100020dec00781bd2b0204d436180230a3e06c4054830700c203741de83c105ea5a0c5d882c9006901860ac91f12b0656040308225121a13bc1274225800241c46e58e5f044a097404e4307801e1dac458873b09ee222c54a8b3d131a0c1c03040a9800201e405483251b9e0184ab0866f04ba0dc4211865f07921e4c73f8a0086f705640de958123e2008c4ac837b0eb60374277810109da39fcb9b44ef8a6652a2276c06101b6311449e833f8b0641ba0cfcf391e16067c7284311972a10545bb413582b21d74aff40e9a3e21b0a011c02301d2018406e90e121f103a60749729026a542a114c2b5051503a60ac96830379008e0ac8023037900d633982f71bea15c442e402381c2039c0748079006a04d4b4187550eba0f9411493db0ed61b0c183908d004628e2183c3b10a3e2bfc59882d90a1a09fc5d983070b5a1c1c25a84f7179e2e5216cc3b5142d08a66ab898b067d04d61b89314806b00d4b9480e7000100d615085d702b25ca403c80e12a160dec3ad8755066604d43b791bd138e202401a41358762243c06d8e7f07c61dac1149282806b08bc4a3831100023b4c84f8e79037a089401a807701d2038434b908f1baa3c8421d808504ba04d416c44e9801e034c3b0844d0ed1137e6ca95e919c513761198d9c89af4c4400b44cb876a1722138c17304e113263978844848b0914a514021ac16187401041138226535a260c3db007512c650a83b7157512be7078c5d1c010dbe6188aa117c2308c1b78b5e895b0ef400644a593f2190c33897f51311128644188e90aa912761ab852900c9123e4dd93b9134112265138a4120fe28ca206d0b30819114617e936883c71e241d641cf84921dbc40781cf03c60b2a157c6bd06390326157876f0e6e0dc4945937126ea435c0ed84510192151c28b848182ce1f72233c2d12fb90d163408057055e1dbc57383712516344c1a294590a2e0b549468474868b1dbc573816702f21d3c1a282b50ec9115e5a791aa887f197441a442d899a1a2405780411065077e3b68d2d03bd100653083fd13010e562b891910f3a467c935438b81ca2ad21c4c88f1e0611ac7d143838b5a10b21bbc6c9265904be0978dfa80fb01f403a853f0e290dbe33c86d682a3054401d435389d604848744351a34e115493585590daa0e2c45542ef930a23bc1d98a2f23ba4312176c8470fee1a4c15dc0b722bd0a06353806483fb46443ce8554817310fc9804083a112457484c403b94f200ec3518c852e6e0e5446492972772375a01dc0b9007647d453c81fd08ce12046088a9b184e2bfc20a80b72e6e0a049dc83ad01050a06140827d06ed0a067338f9b11924a5c91541fd817200ec2338bd8817300ec0fe803b01722a0459f83cd20da15cc5e540b9807629c453c91f500761a7c05b8171017215cc5a44171879a058472f92971e81020e32988d5010502e652c8b2f03e62cfc2478b5081072d6c6088a9b17b20dbc613407b879a2cc2038c17502ee39fa01dca79011a0a3401d806708ce0bbc39e91f500e2182c1d6817127465cdc32993a500f602e4176407b94f21f649d193a5000201ec39e91f500e25cdc3318467051a1dac6d48171020202bc4d984570106094c15d8dfd2bce200c6ee8805121629ca01dc2ef2e6e1cf453c846723ea0eb40dd82810f6236a40bb817506a6003401d82cf121d0a060dc81bb14f2023417783ad2ad61674b9b86630ca61cf4146876b0c7628dca69800f005604041c1800d06a20a0424e8d0b10060c947a8838914b10d4600786e506a10e0e53c808d051a18ec3b582ef0e7a28dc00786e5037206ec23383ad2ad61674b9b818307060d46a1094331d0a47241a84383801e040453c86630ca647d40008283224a12743548803231d0bbe53c808d051a0e543c9847d0706119c0bb81bb02ea0bbc01dc03b1cfd0e5653c8383233a216c23e84670dda1cc40bb8173061a0e541be840088cf15e42334487875a0fa49b3837b017e43e43058483a55a5f9495544339fae06747ac43e987b60b5c9cc83ad2c5a4e4c0bb816702d60ae406083ef000237d42b882b39f4e55f4836425b912e2e1c532825b16d500660bb80191bea19cc2b882b285770aec62643ad83fa186413082ef85720bb633a83ef00023ae46a7887483fb09841d68b192f5e29e42bd86a5078a29c45bb8ba1016e1a2c331865308aa2ee417685af0906285c1df81fd05de38ba1d6c0c304c20eb41f483db05ae4e4c85181fb08662e52241c23f11b256da240cc1115362f640478c2687d30eb42408b94875b09841d68619170e29c45bb8ba1157a285c2b9844e875b1a949ca80c304c21dac1de898d2c7603c4a4b88a51de1054629d815085770fac3ec87132eb1054604c8c6c81871cec39e8151075a1e3406185a5263a169c5a681d88187120c1d6873d0e764eec3c6815101861ce415d84af0b3e10941f442bb875a1cf439d878d02a21ce439882bb29c60bf41be84870b410aee0a881bb09060eb43c6873d0e721cc439d86ed254a0aec951837d0b424ee4243c27d12de049c82442bb9ada0aec32a4483875a120c39e878d02a21cc413082fd06fa41241ca909a89070eb439e873b27761e340a880c30e72120c0468f211e9e0fa40cf8e7917d61682241caff02423c82240caff14e22ee40478b7688fb)) (q (ReplayFast.packedGroup 6 0x346c1f840d780d2006444e803b0a3e02345f090db096e2e02034c13500321cc43c98661113a47d401d876b0bf201a420a81390276147c046814101ae40f43b08c6712c22e048708c01001e15cc4258b1f15be308c172942f0ad605e476341418cc2194c8708e99163e56ba09dc5f90e621d7c5f28767026e420c0078b810ae61364763822b0ad60ac46114139884e09f4a7d912f005a1d9c1848216826b00cc00c87310f261a2c331889d23ea00ec83681350bf201a420a90852a7a109c13e8e75005e1d9c14a9669200d04d6395909d2862421420a8be1011a19d409a8fb10bc22c24147937523061c2c5624135913245bc3ce88b925e21dec2f886ad09ce2f741d88ac50542524c51040698bf22f8404685fb026e2f72019c0190e621e4c32991f5007600cc0468069153e29f420a8135027250c4842801900660234398803b00d21e4c329866123ea2a7c53e813511c222644488415113e1a2c33a916f11721aac248813b153a1c4c3b181392862418c436872b0ed650bc5c093fb096e1c2461f81411cce13d419482cd02a6307c52b413b8e0e59dca40413991aa422209ac5f90bf604dc54e4069803200cc04691f500d204d409285f90bf604dc6068a8a826b30345464125892e100c74b88e080d31cc40258a59003200cc04691f50ed629fc0348a47001e4dd409c8763078e177c949906280d31cac2d786751c1612dc53b404b80321cc401d816f23a900ce44e8a708033012c01980192e8a00ec20493b910b618d4308404b809600cc00c97450e621e4c329889d00761dac20481252772003c03e863b125e00d48f88fd302ee102c16c800c809701a402580332e8a10249dc832d10b5049601d801900661cc43c98409277218ec0bb800d0cc2227448791fb25c501a60258069040a29148f78a6280d3012c01980192e8a47d401d947b00fa058403483cd1e8236a494b82110c1647c4401406982c219d45188a64809700ccba291f50076012ca3d8b8114d62e6c0b880b714ae30845ef404b80765d140258a4d158a04ec56d404b80765d142698a970cea01bc5c0403380660034025876b0e624d4c2808bf9001e1bf400c9745007619d4034838b067a28e40d58327165101a633a8a59150e0eccbcb8a4714960d4446e404b8ed61cc49a9850117f21c4c007803300325d1444e800d00d20ecc0258a4e80d32d6c59f8b4913de2d8a025c24307662b245698ae113922b72019d3530ed6140400c97450e621e4c3318653113a00ec3a283b1009600cc37e800f0e260f0c1b788a70ef241b477b812500d2133c0c191fb037a0a0caa2847e80d3239c3d088e3101a229c1e189f114be094c248927b2846165c2c980af19c60a0c000814503a22af45988bd519cd00ce4a18032809700ec02584cf0269012e9a9850f0a021cc43c9889d007604d48aa9423009622d4291404b80d2012c5b8413587620064ba2889d0076000409a83c103422e0433a8b711a9e2e6a0d0c3b10cea06845b7857109421dec8f588dd234e159c59141a183422dfc2ba8b29034b2ad40d58a68834327e412d413587de21ec0f58eb8803322741f493530032140439887930cc622748fa8bcd090618c200cc7310f26194c44e803b0ed6006498c93ad29de24bc09a91fb02ea1c0209ac13526a600649d69297013104d639887930cc600641d386f929de4c649b3889d07d2194c8fa875f0ec614642228a53235204d200cd7450e621e4c331889d00760ec406e83bf0572121c2d983af03ba006209ac75f0a324aa48a194ec825730cc49d410384aa38f473b8b6504ed033e79b8f8103263c1205dc55516fd02a6081812b096627c204cc60b0f9e019a032cf4f03423c82030c0cf22d900f68378e79034a3c82011c0990075002e01e8023001601842cd81e0807b002c03083e28017002c011859b0b3e05648d580e7007a121411b882d0a8245fc66092ed2c6e0cdc19d92872842253c4b7881b16e90186011859b0b3e4b940328061007a1d741bc4065804600ec04c80110ed6002c2cd8065046e08ccaed92830f221b7437686eb06362fea032c0230016166c0dd86bb046a45fc660873d09f21e42030c00b004601940738485046e0182032c0230b3e0964361859b075a01941b984c280cb008c03f803b013205642a54061878208d48bf400b8046002c1198225001608cc011859b02b2137435d844914b60e5c58880608017008c2cf800b0a7614e4054822f03761aec145823b0d8602ec01d806481770264032c1012daa018417b83ef2ea60192054c0230a7208bc29d859f02b252c4b4183a306fa02a405d809908a20f8205dc03b08da197c192906d0b7a15cc0f7400b8176002c0ac8134801702ec00580230b36070405d80230a82167c3ae822f0d86002c1d683e48383130c1f040bb849e002c1998159017647cc1c240bb804633740dd82288017008c2cf800b01ce121411b8221057d002e011800b0b36167c1118077047608b41b686c302021dbc16b81c10cb6198c05d8803127229c2111c00b049e00440ac83850446096612c81830569096635d8022849f008c1b982258a821aea09accc10a95002e011859b001641ba054c6c3050e0e8a005ca5b004600ec2cd859f0cbe0f548d88259001602a40bb81750f3502a601d865f26ca175c361806116ca0bda030c2f10001008ea4480232379) (q (ReplayFast.packedGroup 6 0x222035c0250032033c01c80c3131a158425a815d0f1e0f1451c806b17362dc42ab887f0ffa02249cd8a1080d7030c0128019019e26342b0815d0f1e02240358038819f00e40678001054e05ac00b803914220fbcbc291ef1411033e00b82b8804b0094067801680e300e404680c30f22434c038845703b231a44ed4071a33a4a5c1ff8b4f00e1009606783ad007200940468281057200041538df52f0a0fa424e837d29aa2802067c3ad004a033c0c9c03906ae0ae40008df502533ae460682f0819f0b441d680252db20eecb1b919d2dca1604b27845707fd00960f1802502d65d72012c3e90072030c012800f131a0b441de8c9305d605740b382cb062a01ae1f78c5310f500961f4837d00d63aa40c98b71016e392405f80c1252e01d40128129019d064e9dc8e49016e2dc2035c03900d64ee48fd8b4f000256e400b8eb880d70fa40358193002e0fba0c9c3e90072096c33a92071462353c4088193032e2de4578877d155d01ae1be803900d63e04093889724e905160b0814481930ef406441d188ce005a0e7c7530851071e385827a83831c0c1fd41b78ae206da00dc91d003506861dd81ce829b05dc0a6419b8d4658d20b8c3d90429054e11d847881b3118c06c4145a1de0e443218648828332ec848413b803e4cc201cc039170d04de16384c8821f048418f83531e2618e423e40b585ae5dac17b409b8f3a0ddc4614039807215d40878b31013602d45d0409b821e2cc404d8b95007215d409b8bc1271e0bbc55e89cf07c241b209bc09b2e8e2e52087ca71007215d40878ba116ee27bc88c8bb309ae285a087c09b28e62e5204dc137007214842ba8bc101362e84903886726422bfc1f48b31016b058403781c714622af450b8679099a2eca04dc13700722f0429085750e1204ec3bc88e511c6239c3f9885f10d2224c3d0892d0a4e15242c9810f07fa2bfc24883e91662117cb20847f08ea285c04d86710d0a09041328bb30cf607442dd8abd016a42ac5df413b876200e42ba870908b62cc406d82d9099a59042008bb2826f00e429084b70aea1c2462387270d8a221c13a90d5174221a424884f103364d6c33e9303142d032e1e882ee807300e45e081370e4e032c96f8ba0826b0f8c20f40cb94e22ddc01c8bc1019604dc1ec821511e61ff447884b704861a7409a8709016e0a7c0fd838707c604ec57f84c70242324442b413b8656433c94b8e5e826f04d45ca40cb80722f0459885090a622af4b128a16807304d45d58137075a032c01c8b5b0c6e5a5c2bc802f25ca109c5978b3f082a4a5c52c81f31cc900e60658137175604d401c8ba10c6e15e401792e5084e2a8c8458a8080732eac01c815d2d2e04dc5d04039826e2e845d58637004e03042bc92e5026a00bc21385352f9600ec1e2876b26561be401c90af091100e622f802f260602bc255969503ca387c01c89b281972eac1d6813700760f1409a8c1116a218dcb4b8579005e057497297cb152630545e98699048602dc22f932b048a1be409d88270ffa0a7c14d81fb019602bc70f9694827748243778a3309f22b5a09bcbab075a15cc2a8803b078a04dc037910514e22ddc55e8a170fae0f040d8842c82734fec257406f82c201bc1d982c50c8619041c9882b2cc904d609a8bc1175652c45d0920711de4dfc5384135975605445df813515fe0cbc09bcbab075a2cc209acbab004615ec01d8125175629c42608b3104862ddc4c9831f2f5e198401d83c509d646dc5d08161097a1f5cb4583b307d9049609a9297024a0ffa09ac1d9024b0ce482440d782d61182054d04d02ee037460540a18e6a263428b84b514b901ee03d8d6680ff4ee41c640699f0e394c0ce904c80cf12a42d496270909016659b8c9280972a9c1594035814220e2019c61f1d2500660198019113a2db401a808d172900d6019889d00322e54019801914ce00cc00c889d00762e3c24b8035016e1fea01ac03b096649eca4384090152019a019c019113a00cc01a80d70096016403f8069082a049484185f90bf6148409b8b8280d300cc034804b26ea016409a84d3155d04d644e806907d22c8a034c04b01ae00cc8fa8d6700d207fc1e9900080d3035c034841515e101a602591f51ace016406b80350066006403481352006420c0ff8521160904d60198019113a01fa034c497024a17e42fd813715f607fc74140598096035c0198019113a01fc02c83112105016606b8019113a0c4444e8019006601fc83180350a42012c01980190e621e4c44e91f5007601fc034800100b2508c7cd8591210101a603482f080ff47d4a9e8427084a00bc03f94210416200a03dc771041d012e025889d0066035c00c808d23ea09f403d831120c5035e01a889d23ea020e5dc8b75181a2e1201ac03b23ea00d45d440698ca60a3c14990031cce4fec189403580321cc48fa803b0ed600d4a188138806b00ec8fa889d0e621e4c345813500d2035c09d872b0ed62e0425b87090ae600d420a88e121b630fc8319089113e13643ac886d1d8e13d4166832926ea2be201ac0190e621e4c330803b17ae00d45f280830fb215aa01ac7310f264d4c3b587590ab610242378035285d04ee39585af0e621dac2d988630ece572c4b08b81001e30d44a084b70ae604ec20a8be1158a2f5c33a8e0b26022cea09dc4b71b1e135426c90791d8e) (ReplayFast.packedGroup 6 0x26a002c0af04920efc00b91390a36059cad482e304a60e1c10e800d077220c43db882f0f8658dc6168005250e028c0738102800b003402d800100c2367c0028da0814732ec051848a82cf005cb1b96e5077e059c3cc811902e6092489c83e50342089210ec0172c6e059cb7283bf043a1e640b982fe843b0efc00b8057049258dc0b396e52272003c28d876f07ca08740d0928d07f20bb4057945c844b1f042c3827283e3161462b41c7801e0b6c026415181b6003209bc0c3004a078201fc12f007e07c2099c4331c41049e5958b25049a2c9a074cb290ae62c9205cc6d905821b4c392409b85fa0bfa047c3ab29de023c16f85e2811f1a14bc394ef0752058c2f1408980fe054401d83c500fe0d6c044808d004a1d9c43184c30bf21bf43898579011e2dfc33a8b29173a2bdc5c68c170b5a12dc8738bcf026e135496e408f80fe00941ad808d10c61c4c37e83c50cea023c04d8ab11566232c555409b8586026c0378573164e2cb4591872f0b45026e5b58b7d164a11541c7408f95e62aa460789f915e1022600f807e810715442b8964880ff01fc71e808f038e020c044407f80fe02e41ee8e771d5215d404d802501d23b2c0998545166e049c05b8224826702e404d80e9004a15f4099408f813638f40e380250466023a0e3ce77243201bc752408f9c7a3aa400b808e8173026cba2809b04ee071c06180b90f29071e73b921904ce3a9204dc333065a39dc12a8ee3024e2afc580845916660b0c3f281c72c0a2eb44778575013612d498041c7957e52c413b849b096e49740e388ef0f3a42fc599853114310cce1968e77066601fc51f433384aa049c2ba8413065f0ec420b432d84aa39dc71e8ee325bd03a609f80258d4e009205ac6a7016900e6074803882571a9c095407b80f600e2010c02100710cae27480388653103401c406780ce00e2192c60700710bfe17f8038806f00dc01c431b868a00e207dc0fb007107c60f88038862b1a9c1f7431387ea00e2188c7bd0071015e02b803884c7098c01c4015802a00e210dc21b00710c264ef80388337066c01c43078caa00e217bd71100710bd6bff8038807f00fc01c40d381a600e214cc29900710bc63fa803885db1e9c01c42eb8d4e0bda04ac095007104ce099803885cb5c5401c42dd8c6600e200fc01f00710b663128038859738dc01c42bf9e3600e215ed70f0071017e02f80388577196401c42b99bda00e208ac11500710ad654480388567225401c42b18ea200e214dd79f00710a5e3a78038852b123401c4293872e00e2147d65900710a1e85980388507139401c427d883600e213dc741007109d620e803884df2a4401c42658cce00e212dc9d10071017602e803884b3606401c424fafa200e2120d635007108ee2e78038846f233c01c42358bea00e2119c789007104ee09d8038845f33cc01c422dad1e00e2115d627007108a6bc18038844b5bb401c4223ae7600e2110c99b0071085ea6b8038842b136c01c4213ac1600e2107c8d300710816a72803883fb52b401c41f3a94e00e20f7c89d007107ae642803883cb478c01c41e391d600e20dfc1bf007107868da803883ab1a9c8fd41938c4e00e20b7c623007104fe3518038825f1a0c01c41218d0200e2089c62f0071040e35382bc81cb12a401c40e3894e00e2067c6bf007102ae361803880ff049c76594b1015609541f2807f019e39dc1099218819f02ac1f2816e815700ec13083dc80ff01fc66d408f9d9615c42a8812706fe44644fd835d1431022613b855101123aa408180250d4600ec25483c51d96049c2528e76811307f44338089157e3b7455440898ae212ec385933311ba469c8ed864b03aa531c5804083810609dc0448abf15521bfc0478ea90ae23b74433879d002e4d3c4fd408f84ee020c044808f004a3b2c34086a301862aa40908d7f134a17e40938b59016e04bc55d408f84ee0224554812101062afc37f8721076212ec2a88255270e0f5c47881270b0e28a40ae967305825e845ed40898106005c1db8a1906ba3f32041c0e507663a9203dc1132c6901ae33a8a6528da15cc137402580d600941f49473098e05ac2474025804a00e433a8a6914c601c66a78a6480d7009403583ad150d01ae22f95bb04c2116c1df8192804b0eb4012801907b601ac972808900e22dc45d48af9011e2e3a038c02500d64b9400c83db011201ec1e280390156020c57a8afd082a01c41b08a00810731840418b9281572bc46308b748113009400c80c300d61e4432983db078a00e404480e3015604fc0ff81e31f620cd4b0f85f908221b7c06780b716e6492c190931103c1033e01c8693052e1fe43ff87a30f3a213c45f8347019d02ae5788f0f0155038e97280e316e904fe153801901861e4432983db078a07fc0f18fb12c3e17e4354813f016e19949258b7283c71a4c44c889f11421e7442787a30576033e41a8b6a8113009400c80c300d61e44331865325ca0f6c1e2803916e22ea457c80b7011223b415091ab1be902262fc952b2bd6492c0f38481254501ae067806b0112078615c80390cea0fbc0008eb9092e0e54424931e82532dbc93082ed0bf207ec5f7933f173d01ae0128019019e01ac3c7975d0252265c3f741298072265c09485b4819f01ac01280190f1e033c6fa92a505ba0b7c35a40cf8fde022601280190f1e)))) (q (q (ReplayFast.packedGroup 6 0x8cb4b808d0066168400680db05a605342834071a962534a02ed4b109c2009c02e80bd01be169a02ec3ff09c200acaba85a480b30ab42ba859480675a5c2bc81770b4900a601980290dfe01245bf805d00e2324c198805880e302341468b8d16fe149473780b714d101765b7804980922dac0b086752ef62182024c6750dae01c2019c0290ed601240b0805d00765ebc011857b0b4a0f1435280330a3e013437f867525a201cc6a78ab080e72b0c0f68ac680bb01240148c9302c219d437f927514622daa024cb6f00522dfc3818049055a324c02cc5752ff10126275876b0b1200ecbd780230af61a942d28033009a01245258a991246247c1d98200809319d4bb98ab480670ffc94b81d880532e8c33a8b891a9e2de2004c01f001213040198137005201244af823680930bfc260837d01120712014c4c1046604fc05f915521be030403c807700ea00a407882f08067002409b813f009100b607280328013002409f802d0093166c03d403385b208ba016c19b001206e409f8049042d002609f8217001200b409f8033048100e62d4843913d900ce0c48f6104725cd2016c009046658644f6823322aa49ec2d481550526007c2a54009801208da00dc3b302790026001803b04521e3409f876b003600247e993fd024226e2004c00905e9006e09f82168013007c004822900761e34001876b02fa5dd44388109001e000c01d85990466555c6d4878d033622f438c81f300e60f72004c00302f205ec41980970595000e09f82450006026c00493e7005a05dc2be87b12b4a05cc01c813f003607bc07a87930dda045200dc003013600b40bb80390ac2046c0a84009800600b40ba80091b120af2004c003005a026c0bb95a502e600e42be801b00121e34019800d01b628ac13a831700ba057c0d38059058203e4384884a8067026c004801b000600b40bb8173007215843b580ed0201002600d8003005a026c0ba81770afa1ec4ad281730072040c0f78c93166e00cc39e8d510d5e036c74d8c1d1f9e3aec7848dc7157e054c55881ad001100ce04d857d03de324c59b801b000600b40ba817729c600e4081836700662d9a02ec05d21d900ce05b8e591c72365c727825d1405006e001802d013605d40bb94e30afa1ec4ad281730072040c097828504fe091c0198c93166e024c04e820906ce2d9c2ea80b706320da400d85751c86514c71c409d827e354421081f48127000c016809b02ee05d409781730072158409f876b07ba0a6c0768e33057100ce0f7823b06020f72001c039013600b42b1856102ba15f4081813f0ed6034c1d8817d006607bc39883c501260f0c129812f04da09a414d800303ca0f742fc8113047a091c10581c30dca1d641aa811d013a03445938b25165e2c8c25b90da81a30e44412882910d21f6c0c381af016e2abc5ba8b6d020a2daa04ec30b0722209441487db035e06a4068858d1ba63eec04e800081a31d145c080d1171e04145d44033813600b42be8103027e0524af480332e6e11f2019c09b005a034c2be8561007204fc3b5878d006646745678b0f0786108438c4033813600b408181492bd2324c2be85610072034c0be817b02ba279c0198f1905ce163426c811b0a561f940a082c50995046e44583dc81a7040c04d857d005a1584069811b1116304c0a495e900b23c6208dc03902a1034e01c81030e620544049c00f01a61d7c03a8296807305ac016c09b00721424016857d0206083c0498c9300fe046c0b393bb2311046e9dc927b2081024e01681032b96433a01cc09b0afa00b4081813f0ed60484131845f0126433c0b686e30df21bacae581eb1926059c1ee95a5301628dc1aa9211039a0104111820a805b026c2be8103027e1dac0d0873d2e6e083c9e8803926ea055c016915524f60a3c0558473027100b60d0820f020600e49ba876b027e026c39e973702ae036c1ba823b0afa4f4418f81cf095e046c0c2802d00bd055e6c493e7051e02ac1e1847300a100e60d0813f2e6e0cdc39e8103192600e40b3927b029100e609f81571b124f9c87c95a5007201e454a82bf0b6217da049c13f0ed6048404941a184c6048404d857d298604fc3b581e1012606820f0d3e7062106860d08c9303de04fc131845f05320bb4284839922ce12ba0e7c1a11926040c0e79375050e48ea0e7caf90343040c09f816703424dd414380db0242117c0b683c3001906864f6809b1aca433a0b3c09b0afa040c59b8c3881e31ce4078409b813653820a9c52b183a27fa08ac30d02a1026e09f809b08be5d0a04dc11502ea026c0b5816502d20af409f8d890442590c33697b10496484208ac2131926040c4f4409b822a026c8ce4115827e5ce2081c13f0ed65ce42a2877121c21cc4b94826308be040c127825b022a0adc195826b0639040e131813f2e72151439881ef04261dac3ab810307320e8420386fa820704fcb9c854521c25ca4109876b039e054c3ab826502aa07bc13192ef08be1cc41ee80212476086412980af0206137c0f783dd063e1d140b3418794ca299c5378c5114c504e606d83c30272061a0b3ce7d00022f540e2410384d209e40c840bba2aa018202ec00f00b9028e43e88e327d202ea032c06520dd026e39e81e0809b053c00781c7009a0d2c5564061a49a0aca02dc0e707ed001600b9637077e092400280252c26) (q (ReplayFast.packedGroup 6 0xa400c801308be01ac33a809f15825dcc53a40298032004ca588b990cbe2c0c011c3e1021d00660098049174a1a3c035801917461c741cf8049002600644ab8ab5059e2e94347806b00462304507402380922e8c33a84cd07822e741e785ee8033004c0248ba50d1e01ac00c802301e6283c01488f311e223bc3d5879d130a2ad426683c116fe2e7441a803b17362bdc29d8383171900ee86b85f92c9a4dc2014c049140e2e92011c01300922e941e8806a8033004c0248ba500d60f4400c804900262e940358d4920d22dfc384802315ee1ca424a82c72f21008e024806b00262e9433a937500361e94534401980922dfc024806b00262e941e2870900324dd400d80a680330f84009c04900260c540358049002629a45bf87090cea5dcc1e68ab500462e6c51c80190a3e5fe45b74023807600a200cc04916fe2e6c9fb883511ce1e8447288a911ba02bc1e08049099a29a434986750d561ac486a85f92a460a845c687651cfe04a2009c76b00d6117c0118019002601cc5328693079a020c50593032c8202bc26683c107fa111c5c1840f1b62288c0958b8903aa09fc3988b0d0321020e3498675054e1a5437b4073802601ac33a8ab12ee62992009d747011a008c035807311ca004c4548b8f0aea3c5cba38023011a00643988a670cea1a4c0d586ab156617e4a1d40738e125d1c0468023003219d441a976f28f210646498a11156e0ec43989303015e003c2668a6b0ebe2e9c34985f9127e5c8c2df4013896e1c24011801900d6239447188e711521e8486a8c9300e62be416383832d6a2e9c0098ba880e7008c0418073156d020eba3808d0046006433a87650bf21aac3498a6a80d701245948b2500d62c9c041802300322cac46f8834810701ac59380491652020c574865f17d9020e33a8097166a01ac59380491652049c591925d11de1e743ba868f0e4e42e419783b1164a117c0ef80cd013e2cb45f99691166501ae5928049165252c4bbe857d16562cd449e843e809301240358675064e2c92035c06b112e005c041868f013615cc3c397f110f2330c1d883c502ba10ac7e6409b9562282cb128a6480d7020c03583bd01361cd421183c5140e2fc4477919112ba028204dc08300d6001404d8ed725be21ea04dc005077a003c3478533295221ec1e297f0810700940418baf0c320baa035c02500d62dec33a809c80d700942a887eb010619d405e834116ca461404d8b8111e623bc22a86190ffa1e742ae8a0b02ba4d941e2939b00d502f605e8b65156200943f5918511de1e745b28017217e282a05ec01716da283455984550e1642fc1db88e519121b3c71d8a66812f1c245924083812e020c0248b228107012433a80831a9e0094592403b87821a240578731001e1dac1c38c6309f200ec4dc88632d3e0c140c7403b870e00ec1ee809f878234b440a849e813b353c5c5409b96d62d945bd40838b12020a04bc589004a020a011c579004500de01b8004800300042c18e790136094404b409b9f923f7c04f809280eb0224048890f08b6026c1ad8075013a00047e480930b063f7c73c809fa9e60a4204ed16727ca602c2c1890707fe27a473c80eb006a279477c4075921e0224048845b013601fc16b835b085653bc1d380752d1a2064ba5834e80eb243c00080751f9209bc2c18eaf1fbd026e9f9895906fa025e2c18125151d0246044890f012e538cabf80910c11025e94b969c80eb486c03a4089921e022404980250012459c00189fd0ae2025c4fd9119155d025e0d883b71432536c5054089921e02249d5837d00fe0be4b4e83588113243c01280c3027e02243c94093948a0edc4fa4089921e0f6c03f837d074a058c012800922ce04fc9f2808903220724b3689f12bd20712044c4692f9901e6090847a80ef496c0cc4075804a00141758a2d050100be01782a480d3169c3e785a880a313140184019ae8e124403480750ac201dc00c807900a2080a03cc49100d201d426286e30dd6000c046807719261d7c04480191702117c012817f00f22bac1814079892201d426286e30dd6000c046807719261d7c04480e108960432028c01919261584001808d004a572c37186eb0eda0144166937507b9006664985610dd61b8c001808d004a1db403c80192b9631343c7809307863fec07e409388be1a240b6407780ea000c046849100ee27c403cc18308fe0d344358db080ef000c03a80690ac20234248802513e2003437c80db00ee04640bf81bd08fe0d3403c8db080ef014418b40758006023424880250eda4c0c867809302ee05d40b9834d012e01dcad2800d121e222c87693130e6207e403a4077800612449818093219e05dc0128076812f569407b40938922000c04689f11926000c046849101264c0c012876d0e620f0c00782570df5024e24893030006023401289f100ef0e040064075892e2b6460e8a0880d34ba424886eb29c201a464987e102ea01d2034c003011a01dc98194e1098a1bac37180250ebe02240ba93fb13b62e041c0815d00d20f1450890af1655022622f847b013e11fa03bd4e10dd605f403ad42f0f2101ce59584d314d501c62a0875b0eaa0aba02ec7e50eed00ce59a8a752c422b02011c05d09c2009cabf802b00465b540b594d31235008e02e84e1004e55fc015802300e200f2011c3e300ba06e4270800904c2) (ReplayFast.packedGroup 6 0x16141f1804912e255ba031c0031762018c032c00307c5018e001833e80b3000c5bd4041911e05dc44d403b800629d2019c0030b0a07c494280648037324c001803b156e29ac5d7801b0026010457c8509004200cc595403b800629ac5d7803b171e05c447790c107b2006c9c0898f16550126001850908e1010653580130082000c18f83e514d62ebc01d8b8f02e223c440983d9003647343a582c316565d2455b403b800629ac5d7801b007614244e78b2b15f2090c024895516e10126001801b007614244e789ad175a2be45358013008307ec0ff81e3175100ee0018baf14d62adc01d8b2b06be337a01dc003156e006c5d78a6b0a62589450840338faa2842014c73702de1c4c184832100161d82010c9cf01f5006e0018b9b175e29ac1ec937f11e6160c5b8906f1b0e115471d83e3002e2842004c9fd182e0014594400380260024001801b192607bc1e28021002e0a6419489d3173628e40a28b2a8043004c004801b192608ec4df804103de2e0400180210092459c5b889f917350086009800900360e0459580130012006c64981ef078a2e0401085730289008600980090076006e00980290036016400480208037004c014823b00b207bc1e280030c6a00cc00d806b1645006e00d81448067004c001803300e501660098029008207bc1e2823b000618d4143801700922b4402c812103fa018c5ba8aaf16de2824578872d0dd1018e4df8067137e1a7c05b806313fa2ad45cf8a0f173a2bdc68882c317de08fc66787f7053d018e25c845500c627e443f887d1f9a12c42d793391c7627ea033ca69012627e202ccb6b16fe2ac4505844f14c9012617f82750a2d00a60098029012a016402480291712004c001801700ce28d45d14059802600a400b809500b2019e1d8808880b300a40098003002e01640248009055a025403381210c6a4ec451a80a311ca239c5078ab512ee25ec57b885f101a224c3d083db05ba0b5c2ca85930b0229a40ee81b1036a06cc2488493016e01bc1ad83630bfe228c8e28501229e53cc40e813306ca1192037c01300120ab409f800313aa1b1c21a8ce50d9e1b4c2fc8b9f07fa1c3c71d80cf045a081c5ce845322c5019e009800900060c7c391807f13aa4a8444989fd0145016600980030c6a00a40248b7f002e282c88c8a6480932dac5bc80290026000c0248b6f00260024156920711a22bc404a874d155d01260098009055a1bfc00180170c6a0f6c16b8b6f1412481c33e934f111228c447181210b26057442f8491075e19b4b3b81c080530124009800316de01245b5804900522c8c1f38161141228c4266867916e500a60248b7900922c8c01480490026000c5b740498026000c31a804909d6019c02c806f034a01ce0098003165101be37f8013000618d40048029164a0ab44f79207146a10dc2688aab11a20ba421a8a5906d6075a02cc4eb00b2004c0018635001201bc0398083036e2c92041ca2b164a25b44b484cd023e2e0a039c6ff055a018c25c89ef240e28d40eb843710fa23441d8836b10be02e49bd406f94b206dc1da89f514ca13344f78a6c80b3004c0018b290026000c5bf82e30c6a300c445805927624bc461784cd1739016625a801300061bfc004897b12ee0ab447288e311ba239c3fe885f21ba1e8427180590b2606d40d9849314d20f3412187cd02464cbc08882a3261501ae59289ef1659019e009800317462e2400980030c6a2ccc22a91d91102239c1f3806f157e286497884cd1769012600980030012160400980090a8a000c31a84048017004c0ad800b00921134033404980160124009815b0892019e00f85468093004cac782bb0649002e009815b0016563c2a291fd2be6019c05540418026084c00480030b0100ee0018b9a8067331455a4029803606da012c013003e084c2bf4017802600dc00b40238dda1be4306856a80330cbc4fe40138046006400980250052117ca39930108b6035c44b86e3096a1bac1d883c5014e286c5c58ac1173200cc581825505862dec01d8bb70b5a531c405403b84aa2c0c342924b0c3617e435c8bbc8067008c00980250052225c22d83b108be035c1e280a7016900a600c80490629008e02480130a120c5400cc013004a18640e8801701920012009c0190046004c01983e100d600a41e8803b01b6225c053403b815e372c83693032c82111c344825308be0f0426681c91b62010478982890c16397c0a18d1d010a0314761906909b2452a019c06b003200a4019802308be004c1e8803b1562133404f813517022e0c5c48d07145900ee03580cb005100ce38480290032004c03583d10066029c06d843f026a324a019c06b00520f44011801908be027c19780a6804700a4347801900d619d40808023059e273c0198a0b141a1c24393824d14220f4485c83b1019a077c5098bf30bde4f7a019c0290d1e2304035402380521a3c035802314161f8c5794023806623bc3ce80290032004c035976f106a284450094b10796008c506403380521a3c035849511822802014c033002600a45d783df0cbe5f7c8364033802600a45d7801900662f0c01d93032c8212441fe8a750d26288c5db84cd1716036c1568575001a087c84a403b8066004c0148baf00320c3c080800d1716273c10f82ab2f8d00ce009801900d619d442c83e3083e00ca014c01305d6))) (q (ReplayFast.packedGroup 6 0xc171810b02e605fc0cf821b27e2243a01ac001002606ec0dc8003003a005c01f80651df9007600081b9037608c4af6808080230004009800713ce00442ce80aa8023279c020889b02e60152001c0010026007c0008013003a012c01a94ef0052001c16a82cb002205d418380028023004c0008035003a012ca7782d5059600141718029011e07dc03f837d002240ac022809102f20bea008c0110026007400282e3009600d4a778029011e07dc01c807f06fa001c035867d076e40cc7df8f7308763a440e980d50946185c57d8853107618542ec82111fd607fc2ed95b5007500e601a804b003a001401482e300fe0df481b902d076e01aa01ac04b003a001401482e300fe0df4003803502fa060c9fd82fa806b004c09082b50f6a4a5cb46817700ed0076171807f06fa012c00e402f82e6042a014c01301ca000200ec0612075006e28095bd006d001e0008013003600bc3a2800700ae00a42fc82e302420394bc38035004a005c97180af00de19a4330845d08fe172c1fe86e7003a064c13e85c7046a1f7c03d40358002001c02c801b005252c4041867d1a9e0052003c0010026006c01782e3006a2db434d8039171a0cbc17280072b6900e638e92df16f900d600094b1003600bc38e803516de1a6c01c839f165100e6000869b05c652c43a280090e3a1c1400294d9141d00d600d802f0e3a00d496f8b6a806b1c7438287450d3625ac96f88f111de43043ce80350072104c85c86430c7e2c9416283430aa60e4a01cc3b3164900d685f92df000a282a017c001005e00cc5cb8b7929621c2c34d8ba308aa00d40028a190cfa0edc85f90b911ca1b3c61240359666302417740338026007c000402f8026000400f803c803713ac171801b020200bc00980010ede0394090970d08b605ac98093fb03061b8c3758038805f004c00080370275006e000801301ca13ac9719303006e0c4a008c5890001001e33e8a0c80030004003802f00360134019816b0022036c00680dd02ee017c0328aa700610046017803302d6001c000804d0e6a12fc3b6801b01fe013c0398061001a41b42ba8011145500ce017800728e20132018c05f00ca41b2005c0dd001500be01a80068047008c2b980e91456430a011c0230f0e12e497b93de804714bc797402180260b4417f83bd05fa014a008c0111472004c26682588023004400982e480230004009802f00365b94007802100222d1c39a84bf0092018401182d30c1a05cc03c8aa6802304bc08b96e5078200cc008806702fe210c2a193b90ad656cc0284011822e04641e080111226151c005818d088622bc05280d9006100ce096817300ea012403090e1006500be1e0802f09c2004c0268085001e1cd43af807d052d02161e0802f09c210bc191801300f31384026853f0a7a0a5432880af00f207a4158400380061822041c003174901d6001827080e7000c106406f80063112035c00307a9019e001839c80c7000c75340618006197a02fc0031761015e001825480a7000cb39404d80061612025c00307c9012600183e0807b000c5e140378006161a01ac0030b0500a60018b98804f000c56040258006286a00ec003176d00560018b8a800f006c003890713d249ec00a83ff089a053c2a340158002004c0df801b000e241c4f4927b01ba0ffc0ed84fb038e014cbbe8a39007a39c2003c001002a001c6c4808b1a3a491a003c001000e004c00d80ab0396056414b4015800e000400981bf0036005404594d3015622140e540158002009400a84e1004e55fc00e4015800e00040098015237a4dd401480e301de4ba2014c013056600d42b44007800200a4012801b000200dc4f480dd0052001c0249155147239c4154888f0712453c01ec25f1df100de07384cf1a4a1452014c00700060004009818b0052590c4c7805f00921102003c001003600542708027005647440038131003b000c01e93171235001e001913d0862000cb218735227a001c0b580db07c202a200aca39213500060018001002a161427580370a12273c1f0865f00965694989804d1cbe015c0b2817702e605d400e83171d86372c78982d305c2240a02bc0030b0a571431d851106450136001801329c602ecae2404b80060004009804b01760484bc98b568097000c00a8585000200dc28489cf0cbe0f84025801a806f000c0008b57000600dc00a8001003605ac0b483e317620304025c099009500de0008037006b05ac0bb8150802b000400a804d227a005498a803500350136009816b02ee05d48f0800d09c2036c1698d3903ce017a00ac00300020054547803702d60f8a01bc00316ae000200ac0010eda004c00d915500c200540ec856d0dc61bac25f8439006b2cdc84b401580364a14af48ed88003000c00a80010b06006c01b95e9120d005600180010b062a3c01b801507360f8a00ac003001a00042c18a8f1f565ff400d8d8b13d2013401a968700e90006001858300264ee4000803d0116052c26780628003000c2c193b90006015c00983e307ca001400a980b00020acc006808b0736246a02bc00300260f941f18005002a602c000800d0736246c1028d34806f000c2c18f4f00263eac0ca8e7927f64554030927b00f1005600983bd006e015c00a8d2d3016018e0de82b3040901260098049077a142418d404980c6000c167800f0592) (q (ReplayFast.packedGroup 5 0x1c5748c2f2962131c032806127922c9a005c0130002002409080e52f0e007c00283b100060b2c23f845d05761264a0380868013000400980e5003e00141d88003001e0b3c6968009059650bc32b802d06260acc02d87df050500260008013000600141d88d2d059e039405780ad00160024040806d053a02aa005c00100260394115800b089659fc03d400b8002004c07295ed01550016006801300020014072801f0242000c1e0800b02fa5c340418ba3141e5dc45b7400b80060f041de800f00be019400580831652283c5f48b6e80170004009876d29620bdc867818503061bac7f28439046d00261458d50800b0014001800d0782002400a80250cfa27e402c40098002004c2a8801f0045001e00980010aa2007c0118056800b12b4001c0010026000c0028017027a2aac01380e52606430c55a400580260004001802713f619f4002801f157e017438e88dd2152581455740058006004c00080270032007c55f871d25be2ac2001c00100260014171832f0006007c1db80090ae6001c5054005800a001e05780010026001c072942f042d00160098001000e00143308216800b004c00080052d1a001c014821700260004165800d116a060c2db85a7003616a2002c0130002001c07280aa8007004c00080e50026001c05580010016004400181bb000a00740c082b704623b8200ec00b00060044002802b003a042a015c3f30015001600b803080070004009802b000e002c019801100060b8c8aa8037006a00bc3b780052d1a550401d8f7b1f4a3e7c7958e17044e051c3a381a300863e2c1a48b0f04f60bcc01c80b301622a0a01dc001002600ac01b800b000e00cc1719155006a00bc00280032d1a55043b78011007639147398e051cda38541138747032e396c1a48b0f04f638b41798047007203540728e688073004c21e803880770004009800b0006001c021819d032a031c79a8f4b1e7a3d1411381470e8e10f41a48b0f04f60bcc01cd3cf0b721c62017c039005e017c79e8f8b032a396a01cc3c3121e394479c81951f0900de2d28000806b000400980e5000201a4005402b801600ac280909a8057002caba81070056053c9d1961900220b8c7b083eb2bfa02b48678477221a00dc235401180260004171801f2e09002e00082e3002200d401480390b52056c45e800b00e100e600080130372007c8e44035800200d401c909b0b3a279a01cc013000e02aa01ac013000e00e2008c0130022001c01a8039a4f602aa01ad1550023279c0088034805f005c03240118002004c0dc80110b3a0854020889b046200ba01ac013002200d40038307007205dc4dd40398026) (ReplayFast.packedGroup 0 0x98001000a000c00f80090042002c0578063076a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37371 : (runProg 6 (evenMask 217) (s37371,get4 s37371 0) p37371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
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
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h62 h64 h78 h79 h87 h96 h102 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37371 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R (R Z7604 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z938,(R (R Z5089 u32 32) u96 96),Z938,Z938⟩,⟨Z1726,(R Z5775 u106 106),Z1726,Z1726⟩,⟨Z2671,Z6922,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z174 68),Z3739,(R (R Z7822 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1124,(R (R Z5264 u87 87) u103 103),Z1124,Z1124⟩,⟨Z1978,Z6162,Z1978,Z1978⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7052 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4126,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R (R Z5440 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2222,(R (R Z6448 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7239,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4442 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1444,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1444,Z1444⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7443 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z7677 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z5141 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u103 103),Z5818,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2699,Z6954,Z2699,Z2699⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3792,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1182,(R Z5294 u87 87),Z1182,Z1182⟩,⟨Z2055,(R (R Z6229 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u117 Z2833 117),Z7095,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4222 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1343,Z5507,Z1343,Z1343⟩,⟨Z2243,(R Z6522 u47 47),Z2243,Z2243⟩,⟨(R u57 Z3002 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4466 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1484,(R (R Z5628 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3337,(R (R Z7482 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5183,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R Z6014 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6983,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3833,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1235,(R (R Z5351 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6318,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4303,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1377,(R Z5541 u103 103),Z1377,Z1377⟩,⟨Z2285,Z6581,Z2285,Z2285⟩,⟨(R u121 Z3040 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4586 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),(R (R Z5649 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2585,(R Z6835 u110 110),Z2585,Z2585⟩,⟨Z3413,Z7513,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3712,(R (R Z7768 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1093,(R Z5232 u87 87),Z1093,Z1093⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6094,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1282,Z5404,Z1282,Z1282⟩,⟨Z2158,(R Z6386 u110 110),Z2158,Z2158⟩,⟨(R u121 Z2932 121),(R Z7185 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1404,Z5569,Z1404,Z1404⟩,⟨Z2334,(R (R Z6650 u64 64) u128 128),Z2334,Z2334⟩,⟨(R Z3100 u128 128),Z7412,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z894,Z4655,Z894,Z894⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5734 u103 103),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2635,Z6896,Z2635,Z2635⟩,⟨Z3471,Z7567,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z964 u87 87),(R (R (R Z5116 u32 32) u96 96) u103 103),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1738 u38 38),(R Z5783 u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2677,Z6933,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3759,(R (R Z7832 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1128,(R (R Z5270 u87 87) u106 106),Z1128,Z1128⟩,⟨(R Z1998 u47 47),Z6178,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7071,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4140 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1330,(R Z5457 u103 103),Z1330,Z1330⟩,⟨Z2226,Z6470,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7252,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4447 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1450,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1450,Z1450⟩,⟨Z2454,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2454,Z2454⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7452 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R Z7687 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5148 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨Z2706,Z6962,Z2706,Z2706⟩⟩,⟨⟨(R u102 Z264 102),Z3799,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1189,(R (R Z5314 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u102 Z2070 102),Z6246,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2878,Z7109,Z2878,Z2878⟩⟩,⟨⟨(R Z540 u79 79),(R Z4242 u87 87),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1353,(R (R Z5513 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2248,(R (R Z6532 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z3012 57),Z7298,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4520 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1496,(R (R Z5633 u32 32) u96 96),Z1496,Z1496⟩,⟨(R (R Z2506 u110 110) u128 128),Z6787,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3352,(R Z7486 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3682,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5198 u87 87) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6030,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1251 57),(R Z5369 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2131 u106 106),(R Z6334 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2916 57),(R Z7159 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4320 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,(R Z5547 u106 106),Z1384,Z1384⟩,⟨(R Z2291 u106 106),(R (R Z6597 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7392 u47 47) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1565 15),(R (R Z5710 u103 103) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2601,(R (R Z6847 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3420,(R (R Z7521 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,(R (R Z7790 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1104,(R (R (R Z5239 u32 32) u87 87) u96 96),Z1104,Z1104⟩,⟨(R u102 Z1954 102),Z6106,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2749 117),(R Z7023 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3879,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,(R (R Z5418 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2162,(R (R Z6400 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u121 Z2936 121),Z7192,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1419 u32 32),Z5585,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2345 u110 110),Z6666,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3104 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z901,Z4672,Z901,Z901⟩,⟨Z1659,(R Z5753 u106 106),Z1659,Z1659⟩,⟨Z2648,Z6902,Z2648,Z2648⟩,⟨Z3493,(R (R Z7577 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R (R Z7642 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R (R Z5120 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1765,Z5792,Z1765,Z1765⟩,⟨Z2683,Z6937,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z213 65),Z3776,(R (R Z7842 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1135,(R Z5277 u87 87),Z1135,Z1135⟩,⟨Z2030,Z6197,Z2030,Z2030⟩,⟨(R u53 Z2809 53),(R Z7078 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4198 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1334,Z5478,Z1334,Z1334⟩,⟨Z2234,(R Z6484 u47 47),Z2234,Z2234⟩,⟨(R u57 Z2956 57),(R Z7262 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4452 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1471 u61 61),(R (R Z5619 u32 32) u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2472,Z6716,Z2472,Z2472⟩,⟨(R Z3258 u128 128),Z7461,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R Z7693 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5159,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5839,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,(R (R Z6970 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u15 Z289 15),Z3806,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1208 u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2076,(R Z6278 u110 110),Z2076,Z2076⟩,⟨(R Z2883 u64 64),(R Z7124 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4261 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1367,(R (R Z5517 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2264,Z6550,Z2264,Z2264⟩,⟨(R u121 Z3026 121),(R (R Z7342 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z758,(R Z4536 u103 103),Z758,Z758⟩,⟨Z1500,(R (R Z5638 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7492,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R (R Z7747 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z5209 u32 32) u87 87) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1864 68),Z6054,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6997 u110 110),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z5376 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2141,Z6350,Z2141,Z2141⟩,⟨(R u57 Z2921 57),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4344,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1389,Z5555,Z1389,Z1389⟩,⟨Z2295,(R Z6618 u47 47),Z2295,Z2295⟩,⟨(R Z3078 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z864,Z4619,Z864,Z864⟩,⟨(R u15 Z1569 15),(R Z5720 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2608,(R (R Z6877 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3427,(R Z7527 u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,(R (R Z7796 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1114,(R (R (R Z5243 u32 32) u87 87) u96 96),Z1114,Z1114⟩,⟨(R u102 Z1966 102),Z6122,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2753,(R (R Z7031 u47 47) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1311,Z1311⟩,⟨(R Z2212 u47 47),Z6414,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),Z7196,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4433 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1424,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1424,Z1424⟩,⟨(R u62 Z2351 62),(R Z6674 u110 110),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3175 62),(R (R Z7433 u64 64) u128 128),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z911,Z4719,Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z5763 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6907,Z2660,Z2660⟩,⟨Z3530,(R Z7584 u110 110),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R Z7656 u110 110),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z5124 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z5810,Z1788,Z1788⟩,⟨Z2693,(R Z6943 u47 47),Z2693,Z2693⟩⟩,⟨⟨Z225,Z3786,(R (R Z7848 u64 64) u128 128),Z225⟩,⟨Z1151,(R Z5287 u87 87),Z1151,Z1151⟩,⟨Z2039,(R Z6221 u47 47),Z2039,Z2039⟩,⟨(R u53 Z2819 53),Z7089,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4212 u87 87) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1338,Z5487,Z1338,Z1338⟩,⟨Z2239,Z6494,Z2239,Z2239⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7286 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4457 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1475,(R (R Z5624 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2485,(R (R Z6730 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3263,Z7472,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R Z7702 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z5166,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5954,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,Z6977,Z2717,Z2717⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5346 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2904,Z7131,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R Z4272 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,(R Z5533 u103 103),Z1373,Z1373⟩,⟨Z2273,Z6564,Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R Z7358 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4564 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5643 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2560,(R (R Z6828 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3378,Z7507,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R (R Z7762 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1087,(R (R (R Z5222 u32 32) u87 87) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1888 53),Z6082,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),Z7004,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),Z5387,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2149,Z6370,Z2149,Z2149⟩,⟨(R u57 Z2928 57),Z7177,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4370 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,Z5560,Z1393,Z1393⟩,⟨(R (R Z2319 u47 47) u61 61),Z6634,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3093,Z7406,Z3093,Z3093⟩⟩,⟨⟨Z888,Z4632,Z888,Z888⟩,⟨(R u15 Z1573 15),(R Z5728 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2613,Z6888,Z2613,Z2613⟩,⟨Z3464,(R (R Z7551 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,(R (R Z7802 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z5259 u87 87) u103 103),Z1118,Z1118⟩,⟨(R u102 Z1973 102),Z6142,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z3910,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1317,(R (R Z5436 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2217,(R Z6434 u110 110),Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z7220,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4438 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1436,Z1436⟩,⟨Z2430,(R (R Z6686 u64 64) u128 128),Z2430,Z2430⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7438,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z916,(R Z5070 u87 87),Z916,Z916⟩,⟨(R u65 Z1703 65),(R Z5769 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,(R Z6914 u47 47),Z2666,Z2666⟩,⟨Z3538,(R (R Z7596 u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R (R Z7617 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z940,(R (R Z5102 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1734 u38 38),(R Z5776 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2672,Z6923,Z2672,Z2672⟩⟩,⟨⟨Z175,Z3741,(R (R Z7826 u64 64) u128 128),Z175⟩,⟨Z1125,(R (R Z5265 u87 87) u103 103),Z1125,Z1125⟩,⟨Z1984,(R (R Z6166 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2783 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4134,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R (R Z5442 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R u57 Z2949 57),(R Z7245 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4444 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1445 u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R (R Z6700 u64 64) u110 110) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7444,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R (R Z7681 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z5142 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5819,Z1815,Z1815⟩,⟨Z2703,Z6957,Z2703,Z2703⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3794,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1183,(R Z5303 u87 87),Z1183,Z1183⟩,⟨(R Z2056 u38 38),(R (R Z6232 u64 64) u128 128),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2834 117),Z7096,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z517,(R Z4223 u87 87),Z517,Z517⟩,⟨Z1344,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1344,Z1344⟩,⟨Z2244,(R Z6524 u47 47),Z2244,Z2244⟩,⟨(R u57 Z3003 57),(R (R Z7292 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4467 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1485,(R (R Z5629 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2502 u110 110),Z6780,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3339,(R (R Z7483 u47 47) u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R (R Z7727 u47 47) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5189,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R Z6018 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6987,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5363 u103 103) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6322,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u128 128),(R (R Z7144 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4314,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1378,(R Z5542 u106 106),Z1378,Z1378⟩,⟨Z2287,(R Z6585 u110 110),Z2287,Z2287⟩,⟨(R u121 Z3041 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4590,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5651 u32 32) u96 96),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2598,(R (R Z6838 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3415,Z7516,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3713,(R (R Z7781 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1098,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R (R Z6098 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),(R Z7018 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z5405,Z1288,Z1288⟩,⟨Z2159,(R Z6390 u47 47),Z2159,Z2159⟩,⟨(R u121 Z2933 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1409,Z5573,Z1409,Z1409⟩,⟨Z2336,(R (R Z6652 u64 64) u128 128),Z2336,Z2336⟩,⟨(R Z3101 u128 128),Z7415,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z895,Z4656,Z895,Z895⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5737 u103 103),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2639,(R Z6897 u110 110),Z2639,Z2639⟩,⟨Z3488,Z7568,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z7633,(R u1 Z14 1)⟩,⟨(R Z966 u87 87),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u102 Z1744 102),(R Z5785 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2679,Z6934,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3762,(R (R Z7836 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1130,(R (R Z5271 u87 87) u106 106),Z1130,Z1130⟩,⟨(R Z2001 u47 47),Z6182,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z7072,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z4166,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R Z5461 u103 103),Z1331,Z1331⟩,⟨Z2228,Z6474,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7253 u110 110),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4448 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1455,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1455,Z1455⟩,⟨Z2465,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2465,Z2465⟩,⟨Z3255,(R Z7457 u110 110),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7688,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z5149 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5831,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z6963,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z268 78),Z3801,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1192,(R (R Z5327 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u102 Z2071 102),Z6254,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2880 u64 64),(R (R Z7117 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4243 u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1358,(R (R Z5514 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2254,Z6534,Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z7303 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4524 u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1497,(R (R Z5634 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2507,(R (R Z6792 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3353,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3683,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5200 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z6034,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6992,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R Z5373 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2137,Z6342,Z2137,Z2137⟩,⟨(R u57 Z2917 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4328 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1386,(R Z5548 u106 106),Z1386,Z1386⟩,⟨(R Z2292 u106 106),(R (R Z6600 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3074 u64 64),(R Z7393 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4599,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,(R (R Z5713 u103 103) u106 106),Z1566,Z1566⟩,⟨Z2602,(R (R Z6855 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3422,Z7522,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,(R (R Z7791 u47 47) u110 110),(R u68 Z163 68)⟩,⟨Z1105,(R (R (R Z5240 u32 32) u87 87) u96 96),Z1105,Z1105⟩,⟨(R u102 Z1957 102),Z6110,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2750 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,(R Z5421 u106 106),Z1302,Z1302⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z7193,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2346 u110 110),(R (R Z6670 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7425,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z903,Z4676,Z903,Z903⟩,⟨(R u1 Z1663 1),(R Z5755 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6904,Z2649,Z2649⟩,⟨Z3495,Z7578,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7643,(R u1 Z18 1)⟩,⟨Z970,(R (R Z5121 u32 32) u96 96),Z970,Z970⟩,⟨Z1771,Z5795,Z1771,Z1771⟩,⟨Z2684,Z6940,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z214 65),Z3778,(R (R Z7843 u47 47) u110 110),(R u65 Z214 65)⟩,⟨Z1137,(R Z5281 u87 87),Z1137,Z1137⟩,⟨Z2035,Z6206,Z2035,Z2035⟩,⟨(R u53 Z2810 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4201 u32 32) u87 87) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1335,Z5480,Z1335,Z1335⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨(R u121 Z2974 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4453 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1472 u61 61),(R (R Z5620 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6719,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3259 u128 128),(R Z7464 u110 110),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3603,Z7695,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z5161,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5842,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2714,Z6972,Z2714,Z2714⟩⟩,⟨⟨(R u15 Z290 15),Z3823,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1221,(R (R Z5343 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2081 u103 103),Z6286,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2885 u64 64),Z7126,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4262 u32 32) u96 96),Z546,Z546⟩,⟨Z1368,(R (R Z5518 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2266,(R Z6554 u110 110),Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z7344,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4551 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u62 Z1507 62),(R (R Z5639 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6820,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R (R Z7500 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,(R (R Z7753 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1076,(R (R Z5211 u87 87) u103 103),Z1076,Z1076⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z6998 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5378 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6354,Z2145,Z2145⟩,⟨(R u57 Z2922 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4352,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,Z5556,Z1390,Z1390⟩,⟨Z2302,(R (R Z6626 u64 64) u128 128),Z2302,Z2302⟩,⟨Z3086,Z7398,Z3086,Z3086⟩⟩,⟨⟨Z882,Z4624,Z882,Z882⟩,⟨(R u15 Z1570 15),(R Z5721 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2609,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2609,Z2609⟩,⟨Z3428,Z7529,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,Z7797,(R u68 Z167 68)⟩,⟨Z1115,(R (R (R Z5244 u32 32) u87 87) u96 96),Z1115,Z1115⟩,⟨(R u102 Z1969 102),Z6126,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2754 53),(R Z7032 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3884,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1313,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨Z2213,Z6416,Z2213,Z2213⟩,⟨(R u121 Z2941 121),(R Z7198 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4434 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1429,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1429,Z1429⟩,⟨(R u62 Z2354 62),(R Z6678 u47 47),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3178 62),Z7434,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z913,Z4727,Z913,Z913⟩,⟨(R u65 Z1694 65),(R Z5764 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z6908,Z2661,Z2661⟩,⟨Z3531,Z7586,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,(R (R Z7659 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R Z5126 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5813,Z1789,Z1789⟩,⟨Z2694,(R (R Z6945 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z228,Z3787,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z228⟩,⟨Z1153,(R Z5288 u87 87),Z1153,Z1153⟩,⟨Z2040,(R Z6222 u47 47),Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R Z7091 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4214 u87 87) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z5499,Z1339,Z1339⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨Z2999,(R (R Z7287 u47 47) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4458 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1476,(R (R Z5625 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2487,Z6733,Z2487,Z2487⟩,⟨Z3317,(R (R Z7473 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R (R Z7704 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z5171,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5982,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2718,(R Z6978 u110 110),Z2718,Z2718⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3829,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2906 u128 128),Z7132,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4275 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1374,(R Z5535 u103 103),Z1374,Z1374⟩,⟨Z2274,(R (R Z6565 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4566 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1531,(R (R Z5644 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2576,Z6831,Z2576,Z2576⟩,⟨Z3380,(R Z7508 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3707,(R (R Z7763 u47 47) u110 110),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5224 u87 87) u103 103),Z1088,Z1088⟩,⟨(R Z1893 u38 38),(R Z6086 u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u117 Z2741 117),(R Z7005 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),Z5390,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R (R u57 Z2929 57) u61 61),Z7178,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4372 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5562,Z1394,Z1394⟩,⟨(R Z2320 u61 61),(R Z6638 u110 110),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3094,(R Z7407 u110 110),Z3094,Z3094⟩⟩,⟨⟨Z889,Z4647,Z889,Z889⟩,⟨Z1592,(R Z5731 u103 103),Z1592,Z1592⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,⟨Z3465,(R (R Z7556 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R (R Z7811 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1119,(R (R Z5260 u87 87) u103 103),Z1119,Z1119⟩,⟨(R (R u102 Z1974 102) u110 110),Z6150,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2760 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3914,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R (R Z5437 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2219,(R Z6438 u47 47),Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z7229,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4439 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1441 u96 96),(R (R (R Z5607 u32 32) u96 96) u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2433,(R (R Z6688 u64 64) u128 128),Z2433,Z2433⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7440 u110 110),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z917,(R (R Z5075 u32 32) u96 96),Z917,Z917⟩,⟨Z1706,(R Z5770 u106 106),Z1706,Z1706⟩,⟨Z2667,(R (R Z6916 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3539,Z7597,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R (R Z7622 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z941,Z5106,Z941,Z941⟩,⟨(R Z1735 u38 38),(R Z5779 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2674,(R Z6928 u110 110),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u1 Z176 1)⟩,⟨Z1126,(R (R Z5267 u87 87) u103 103),Z1126,Z1126⟩,⟨Z1990,(R (R Z6168 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7068,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4137 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R Z5454 u103 103) u106 106),Z1328,Z1328⟩,⟨Z2224,Z6462,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4445 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1446 u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6702 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7449 u110 110),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z5143 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u103 103),Z5824,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2704,(R (R Z6958 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z262 78),Z3795,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1185,(R Z5304 u87 87),Z1185,Z1185⟩,⟨(R u102 Z2067 102),Z6234,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2843 117),Z7098,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z529,(R Z4228 u87 87),Z529,Z529⟩,⟨Z1347,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1347,Z1347⟩,⟨Z2245,Z6526,Z2245,Z2245⟩,⟨(R u57 Z3010 57),Z7296,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4468 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1487,(R (R Z5631 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2503 u110 110) u128 128),Z6781,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3341,(R Z7484 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3661,(R Z7728 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z5195 u32 32) u87 87) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),Z6022,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z6988 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z5366 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6326,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2911 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4317 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1379,(R Z5543 u106 106),Z1379,Z1379⟩,⟨(R Z2289 u106 106),(R Z6592 u47 47),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,(R Z7388 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z819 1),Z4592,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1553,(R (R Z5708 u103 103) u106 106),Z1553,Z1553⟩,⟨Z2599,Z6839,Z2599,Z2599⟩,⟨Z3417,(R Z7518 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3716,(R (R Z7786 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1101,(R (R (R (R Z5237 u32 32) u87 87) u96 96) u106 106),Z1101,Z1101⟩,⟨(R u117 Z1917 117),(R (R Z6100 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),(R Z7019 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3877,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1291,Z5409,Z1291,Z1291⟩,⟨Z2160,Z6394,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7190,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1415 u32 32),Z5581,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2342 u110 110),Z6654,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3102,Z7417,Z3102,Z3102⟩⟩,⟨⟨Z897,Z4659,Z897,Z897⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5746 u103 103),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2645,(R (R Z6900 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3489,(R Z7574 u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7639 u110 110),(R u1 Z15 1)⟩,⟨Z967,(R (R Z5118 u32 32) u96 96),Z967,Z967⟩,⟨(R u102 Z1750 102),Z5790,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,Z6935,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u65 Z206 65)⟩,⟨Z1132,(R (R Z5272 u87 87) u106 106),Z1132,Z1132⟩,⟨(R Z2002 u47 47),Z6186,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2807 53),Z7074,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,(R Z4194 u87 87),Z436,Z436⟩,⟨Z1332,(R Z5463 u103 103),Z1332,Z1332⟩,⟨Z2232,(R Z6478 u110 110),Z2232,Z2232⟩,⟨(R u57 Z2954 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4449 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1469 u61 61),(R (R Z5617 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2467,(R (R Z6710 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3256,(R Z7458 u47 47),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3599,Z7691,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z5150 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5832,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2709,(R Z6967 u110 110),Z2709,Z2709⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3803,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1203 u32 32),(R Z5329 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u102 Z2072 102),Z6270,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2881 u64 64),Z7119,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z543,(R Z4244 u87 87),Z543,Z543⟩,⟨Z1363,(R (R Z5515 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2258,Z6542,Z2258,Z2258⟩,⟨(R u57 Z3014 57),(R Z7304 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4528 u103 103),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1498,(R (R Z5635 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6797,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R (R Z7488 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R Z7738 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5201 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z6042,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6995,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R Z5374 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2138,(R (R Z6346 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u57 Z2918 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4336,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1387,Z5551,Z1387,Z1387⟩,⟨Z2293,Z6602,Z2293,Z2293⟩,⟨(R Z3075 u64 64),(R (R (R Z7394 u64 64) u110 110) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4600,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1567 15),(R Z5717 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2606,(R (R Z6868 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3424,Z7525,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3722,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u68 Z164 68)⟩,⟨Z1107,(R (R (R Z5241 u32 32) u87 87) u96 96),Z1107,Z1107⟩,⟨(R u102 Z1962 102),Z6114,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2751 117),(R Z7027 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1305,Z5428,Z1305,Z1305⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z7194,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z644,(R (R (R Z4431 u32 32) u96 96) u106 106),Z644,Z644⟩,⟨Z1422,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1422,Z1422⟩,⟨Z2347,(R (R Z6672 u64 64) u128 128),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7428,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z905,Z4683,Z905,Z905⟩,⟨(R u1 Z1666 1),(R Z5761 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6905,Z2658,Z2658⟩,⟨Z3498,Z7579,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7647,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z5122 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z5807,Z1782,Z1782⟩,⟨Z2689,Z6941,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z218 65),Z3780,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u65 Z218 65)⟩,⟨Z1146,(R Z5282 u87 87),Z1146,Z1146⟩,⟨Z2036,Z6210,Z2036,Z2036⟩,⟨(R u53 Z2817 53),Z7086,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4202 u32 32) u87 87) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1336,Z5484,Z1336,Z1336⟩,⟨Z2237,(R (R Z6490 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z2976 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4454 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1473 u61 61),(R (R Z5621 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6725,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3260 u128 128),Z7466,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z5164,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5849,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,Z6973,Z2715,Z2715⟩⟩,⟨⟨(R u15 Z295 15),Z3826,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1224,(R (R Z5344 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2083,(R (R Z6290 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2895,(R (R Z7127 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4263 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1370,(R (R Z5520 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2267,(R Z6558 u47 47),Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R Z7349 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4552 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u62 Z1509 62),(R (R Z5640 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6823,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,Z7502,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,Z7757,(R u4 Z146 4)⟩,⟨Z1077,(R Z5214 u87 87),Z1077,Z1077⟩,⟨(R u53 Z1885 53),Z6074,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z5379 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2147,Z6358,Z2147,Z2147⟩,⟨(R u57 Z2926 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4368,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1391,Z5558,Z1391,Z1391⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z6628 u64 64) u128 128),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3088,Z7400,Z3088,Z3088⟩⟩,⟨⟨Z885,Z4626,Z885,Z885⟩,⟨Z1571,(R Z5724 u103 103),Z1571,Z1571⟩,⟨Z2610,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2610,Z2610⟩,⟨Z3460,(R (R Z7530 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R Z7799 u110 110),(R u68 Z168 68)⟩,⟨Z1116,(R (R (R Z5246 u32 32) u87 87) u96 96),Z1116,Z1116⟩,⟨(R (R u102 Z1971 102) u110 110),Z6130,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z3885,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1315,(R (R Z5434 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2215 u47 47),Z6422,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),(R Z7199 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4436 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1430,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1430,Z1430⟩,⟨(R u62 Z2360 62),Z6682,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7435,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z914,(R (R (R Z5060 u32 32) u87 87) u96 96),Z914,Z914⟩,⟨(R u65 Z1698 65),(R Z5765 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z6910,Z2663,Z2663⟩,⟨Z3534,(R (R Z7587 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R (R Z7666 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5138 u103 103) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,Z5815,Z1805,Z1805⟩,⟨Z2697,Z6946,Z2697,Z2697⟩⟩,⟨⟨(R Z249 u14 14),Z3789,(R (R (R Z7851 u64 64) u110 110) u128 128),(R Z249 u14 14)⟩,⟨Z1154,(R Z5292 u87 87),Z1154,Z1154⟩,⟨(R Z2052 u38 38),(R Z6224 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2821 53),Z7093,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,(R Z4220 u87 87),Z493,Z493⟩,⟨Z1340,Z5500,Z1340,Z1340⟩,⟨Z2241,(R Z6517 u110 110),Z2241,Z2241⟩,⟨(R u57 Z3000 57),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4460 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1479,(R (R Z5626 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2489,Z6734,Z2489,Z2489⟩,⟨Z3331,(R (R Z7478 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,(R (R Z7717 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z5174,Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5990,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z6979 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3830,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2102 57),Z6306,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2907 u128 128),(R Z7133 u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4276 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,(R Z5536 u103 103),Z1375,Z1375⟩,⟨Z2276,(R (R Z6566 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z3038 121),(R Z7366 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4567 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u78 Z1532 78),(R (R Z5646 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2581,Z6832,Z2581,Z2581⟩,⟨Z3382,(R (R Z7511 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3708,(R (R (R Z7765 u64 64) u110 110) u128 128),(R u4 Z155 4)⟩,⟨Z1090,(R Z5229 u87 87),Z1090,Z1090⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6090 u47 47),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2742 117),(R Z7006 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5393,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2154,Z6378,Z2154,Z2154⟩,⟨(R u121 Z2930 121),Z7179,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z599,(R Z4382 u106 106),Z599,Z599⟩,⟨Z1398,Z5563,Z1398,Z1398⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6642 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3098,Z7409,Z3098,Z3098⟩⟩,⟨⟨Z890,Z4651,Z890,Z890⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5732 u103 103),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2623,Z6892,Z2623,Z2623⟩,⟨Z3467,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u68 Z172 68)⟩,⟨Z1120,(R (R Z5261 u87 87) u103 103),Z1120,Z1120⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6154 u110 110),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7038,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3922 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R (R Z5438 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2220,(R Z6440 u47 47),Z2220,Z2220⟩,⟨Z2946,(R Z7235 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4440 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1442 u96 96),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2439,(R Z6694 u110 110),Z2439,Z2439⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7441 u47 47),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z924,(R Z5077 u103 103),Z924,Z924⟩,⟨Z1712,(R Z5771 u106 106),Z1712,Z1712⟩,⟨Z2668,Z6917,Z2668,Z2668⟩,⟨Z3540,(R Z7601 u110 110),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R (R (R Z7629 u64 64) u110 110) u128 128),(R u1 Z12 1)⟩,⟨Z958,Z5109,Z958,Z958⟩,⟨Z1736,(R Z5780 u106 106),Z1736,Z1736⟩,⟨Z2675,(R (R Z6931 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z180 1),Z3758,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1127,(R (R Z5269 u87 87) u106 106),Z1127,Z1127⟩,⟨Z1996,Z6174,Z1996,Z1996⟩,⟨(R u117 Z2786 117),Z7069,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4138 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,(R Z5455 u103 103),Z1329,Z1329⟩,⟨Z2225,Z6466,Z2225,Z2225⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7248,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4446 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1447,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R (R Z6705 u47 47) u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7450 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z5144 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1817 u103 103),Z5828,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,Z6961,Z2705,Z2705⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3797,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1186,(R Z5309 u87 87),Z1186,Z1186⟩,⟨(R u102 Z2068 102),Z6238,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2859,Z7108,Z2859,Z2859⟩⟩,⟨⟨Z535,(R Z4236 u87 87),Z535,Z535⟩,⟨Z1349,(R (R Z5512 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2246,(R (R Z6530 u64 64) u128 128),Z2246,Z2246⟩,⟨(R u57 Z3011 57),Z7297,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4516 u103 103) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1495,(R (R Z5632 u32 32) u96 96),Z1495,Z1495⟩,⟨(R (R Z2504 u110 110) u128 128),Z6782,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3351,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3680,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5197 u87 87) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R (R Z6028 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6989 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5368 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6330,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4318 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1381,(R Z5544 u106 106),Z1381,Z1381⟩,⟨(R Z2290 u106 106),Z6594,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3072,(R (R Z7391 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),Z4596,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R (R Z5709 u103 103) u106 106),Z1564,Z1564⟩,⟨Z2600,Z6843,Z2600,Z2600⟩,⟨Z3418,Z7520,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3718,(R Z7788 u47 47),(R u68 Z161 68)⟩,⟨Z1103,(R (R (R Z5238 u32 32) u87 87) u96 96),Z1103,Z1103⟩,⟨(R u102 Z1951 102),Z6102,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2748 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3878,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,Z5412,Z1299,Z1299⟩,⟨Z2161,(R (R Z6398 u64 64) u128 128),Z2161,Z2161⟩,⟨(R u121 Z2935 121),Z7191,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1418,Z5583,Z1418,Z1418⟩,⟨(R Z2344 u110 110),(R Z6658 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3103 u128 128),Z7421,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z899,Z4660,Z899,Z899⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5749 u103 103),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2646,Z6901,Z2646,Z2646⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z7641,(R u1 Z16 1)⟩,⟨(R Z968 u87 87),(R (R Z5119 u32 32) u96 96),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1762 u106 106),Z5791,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z6936,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3775,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1134,(R (R Z5274 u87 87) u106 106),Z1134,Z1134⟩,⟨(R Z2003 u47 47),Z6194,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z7076,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R Z4196 u87 87),Z440,Z440⟩,⟨Z1333,(R Z5469 u106 106),Z1333,Z1333⟩,⟨Z2233,(R Z6482 u47 47),Z2233,Z2233⟩,⟨(R u57 Z2955 57),(R Z7261 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4450 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1470 u61 61),(R (R Z5618 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2469,(R (R Z6712 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3257,(R (R Z7460 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3601,Z7692,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z5154 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5834,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,(R Z6968 u47 47),Z2710,Z2710⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3805,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1207 u32 32),(R (R (R Z5341 u32 32) u96 96) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,Z6274,Z2073,Z2073⟩,⟨Z2882,Z7122,Z2882,Z2882⟩⟩,⟨⟨(R Z544 u79 79),Z4258,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1364,(R (R Z5516 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2259,Z6544,Z2259,Z2259⟩,⟨(R u57 Z3015 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4532 u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1499,(R (R Z5637 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6801,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,(R (R Z7740 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5204 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z6046,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6996,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1265 121),(R Z5375 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2140,(R (R Z6348 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u57 Z2920 57),(R (R Z7167 u47 47) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4340,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨(R Z2294 u106 106),(R Z6614 u110 110),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3077 u64 64),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z859,Z4604,Z859,Z859⟩,⟨Z1568,(R Z5719 u103 103),Z1568,Z1568⟩,⟨Z2607,(R (R Z6873 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3425,Z7526,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3724,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1113,(R (R (R Z5242 u32 32) u87 87) u96 96),Z1113,Z1113⟩,⟨(R u102 Z1963 102),Z6118,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2752 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,Z5430,Z1310,Z1310⟩,⟨(R Z2210 u47 47),Z6412,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2939 121),Z7195,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z645,(R (R (R Z4432 u32 32) u96 96) u106 106),Z645,Z645⟩,⟨Z1423,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1423,Z1423⟩,⟨Z2349,(R Z6673 u110 110),Z2349,Z2349⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7431 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z908,Z4707,Z908,Z908⟩,⟨(R u65 Z1689 65),(R Z5762 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6906,Z2659,Z2659⟩,⟨Z3505,Z7580,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7651 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z5123 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z5808,Z1787,Z1787⟩,⟨Z2692,(R Z6942 u110 110),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1150,(R Z5285 u87 87),Z1150,Z1150⟩,⟨Z2038,(R Z6218 u110 110),Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z7087,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4204 u32 32) u87 87) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1337,Z5485,Z1337,Z1337⟩,⟨Z2238,(R (R Z6492 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4456 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1474,(R (R Z5622 u32 32) u96 96),Z1474,Z1474⟩,⟨(R (R Z2478 u47 47) u64 64),Z6726,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3261 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,Z7699,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5165,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5851,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,Z6976,Z2716,Z2716⟩⟩,⟨⟨(R u15 Z301 15),Z3827,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5345 u32 32) u96 96),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,Z7128,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4264 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,(R (R Z5532 u103 103) u106 106),Z1372,Z1372⟩,⟨Z2268,Z6562,Z2268,Z2268⟩,⟨(R u121 Z3029 121),(R (R Z7352 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4560 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u62 Z1518 62),(R (R Z5642 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6824,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,Z7503,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3694,(R (R Z7758 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1079,(R Z5215 u87 87),Z1079,Z1079⟩,⟨(R u53 Z1887 53),Z6078,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2739 117),Z7002,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),Z5386,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2148,Z6362,Z2148,Z2148⟩,⟨(R u57 Z2927 57),Z7173,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4369 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,Z5559,Z1392,Z1392⟩,⟨(R (R Z2318 u47 47) u61 61),Z6630,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3092,Z7401,Z3092,Z3092⟩⟩,⟨⟨Z887,Z4628,Z887,Z887⟩,⟨(R u15 Z1572 15),(R Z5725 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2611,(R (R Z6883 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3462,Z7534,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,Z7801,(R u68 Z169 68)⟩,⟨Z1117,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1117,Z1117⟩,⟨(R (R u102 Z1972 102) u110 110),Z6133,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2757 53),(R Z7034 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R Z5435 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2216,Z6430,Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4437 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1435,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1435,Z1435⟩,⟨Z2428,(R (R Z6685 u64 64) u128 128),Z2428,Z2428⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7436,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z915,(R Z5064 u87 87),Z915,Z915⟩,⟨(R u65 Z1700 65),(R Z5768 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6913 u110 110),Z2665,Z2665⟩,⟨Z3536,Z7588,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R (R Z7672 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z5139 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u103 103),Z5817,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2698,Z6952,Z2698,Z2698⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3791,(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z250 u14 14) u38 38)⟩,⟨Z1155,(R Z5293 u87 87),Z1155,Z1155⟩,⟨(R Z2053 u38 38),Z6226,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2822 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4221 u87 87),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1341,Z5505,Z1341,Z1341⟩,⟨Z2242,(R Z6518 u110 110),Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7290 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4465 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1481,(R (R Z5627 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2498,(R (R Z6747 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3335,(R Z7479 u110 110),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5179,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3832,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1234 u96 96),(R (R Z5349 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2121 121),Z6310,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,Z7135,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),Z4291,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1376,(R Z5538 u103 103),Z1376,Z1376⟩,⟨Z2278,(R (R Z6568 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u121 Z3039 121),(R Z7367 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z811,(R Z4579 u106 106),Z811,Z811⟩,⟨(R u78 Z1534 78),(R (R Z5647 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2582,Z6834,Z2582,Z2582⟩,⟨Z3412,Z7512,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3710,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1092,(R Z5231 u87 87),Z1092,Z1092⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6092 u47 47),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2743 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,Z6382,Z2157,Z2157⟩,⟨(R u121 Z2931 121),(R Z7184 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4398,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1403,Z5568,Z1403,Z1403⟩,⟨Z2332,Z6646,Z2332,Z2332⟩,⟨(R Z3099 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z892,Z4652,Z892,Z892⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5733 u103 103),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2634,Z6895,Z2634,Z2634⟩,⟨Z3470,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3738,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1123,(R (R Z5263 u87 87) u103 103),Z1123,Z1123⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6158 u47 47),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2780 117),Z7042,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4122 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R Z5439 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2221,Z6442,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7237 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4441 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1443 u96 96),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2448 u103 103),(R (R (R Z6697 u64 64) u110 110) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩,⟨⟨Z935,Z5079,Z935,Z935⟩,⟨Z1720,(R Z5774 u106 106),Z1720,Z1720⟩,⟨Z2670,Z6921,Z2670,Z2670⟩,⟨Z3542,(R Z7602 u47 47),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37371 ok37371)
