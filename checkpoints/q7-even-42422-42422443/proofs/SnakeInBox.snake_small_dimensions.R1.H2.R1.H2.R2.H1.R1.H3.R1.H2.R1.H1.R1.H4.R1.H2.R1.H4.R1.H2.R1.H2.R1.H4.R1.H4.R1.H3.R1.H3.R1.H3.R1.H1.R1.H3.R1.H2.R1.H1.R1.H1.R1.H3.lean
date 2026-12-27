import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27182 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126452897726494) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 123157785346106) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 6936696424625011425292) (lf 13624713411) (lf 13624713411)) (lf 7449927727)) (node (node (lf 1006739467) (lf 1026943869269082208) (lf 1006739467) (lf 1006739467)) (node (lf 846773498580123788) (lf 9371873843126332932172) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980237) (lf 6789077440436839301140) (lf 13758980237) (lf 13758980237)) (lf 2056379)) (node (node (lf 1812111379) (lf 123151745499164) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 1022435872601735188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 7010555464011580047382) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3309861)) (node (node (lf 102264984453258) (lf 1080987063388209182) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 1022424879364341808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101206689) (lf 7231979448788838760480) (lf 15101206689) (lf 15101206689)) (lf 3514795))) (node (node (node (lf 1204363) (lf 12080685108) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 117661435084876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 7010609501709550452748) (lf 56630687948871) (lf 56630687948871)) (lf 958547)) (node (node (lf 42333143965709) (lf 1117019159478976519) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155279) (lf 9150621013826612281444) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198023) (lf 7010483405318030360596) (lf 13893198023) (lf 13893198023)) (lf 8389599329)) (node (node (lf 10182728842672787832836) (lf 11543085086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846776247694688404) (lf 1022413882771505178) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691900403601495359512) (lf 7010483408616565243930) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3424565)) (node (node (lf 18144022454287) (lf 126455380754476) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224218816401005428890) (lf 124807187071036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 6789194543922755797030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391))) (node (node (node (lf 188423) (lf 13825515598) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 131955757547606) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 7231799294908138962958) (lf 7047028807) (lf 7047028807)) (lf 8121131109)) (node (node (lf 81605370651179753903570950) (lf 1080959575597105180) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524526737) (lf 1130506869958737932) (lf 97318524526737) (lf 97318524526737)) (node (lf 132506252353743) (lf 828743702276407316) (lf 132506252353743) (lf 132506252353743)) (lf 3326217)) (node (node (lf 963870386017198214) (lf 1116994970222805022) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642841255) (lf 1022420480244023328) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558312547387064346) (lf 7010591495007622332442) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3162431)) (node (node (lf 53328528777241) (lf 138550143057966) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 5682236762817187397644) (lf 139100905971885) (lf 139100905971885)) (node (lf 108807751488355205487591464) (lf 7969930289725995352120) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539325))) (node (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 6936696425724523053070) (lf 6107553867) (lf 6107553867)) (lf 8121032761)) (node (node (lf 3288604689) (lf 13690830876) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1022424877082640398) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 7969687076654419230742) (lf 1761491) (lf 1761491)) (lf 3277079)) (node (node (lf 14563877015) (lf 1080976068271767582) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974313) (lf 1022431475628900388) (lf 101717107974313) (lf 101717107974313)) (node (lf 17047486670) (lf 6789194540624220913696) (lf 17047486670) (lf 17047486670)) (lf 3244369)) (node (node (lf 12013838499) (lf 9297996782744185028662) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672799) (lf 5903633720499123699724) (lf 69823216672799) (lf 69823216672799)) (lf 137454121730218) (lf 126452897726492)))) (node (node (node (node (lf 286731) (lf 139647037456414) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 138550948364346) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 7969714092754625363980) (lf 1613893) (lf 1613893)) (lf 1974385)) (node (node (lf 10403029131) (lf 1080987064931844192) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 8855464088253328293964) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758931085) (lf 6125012668180596998164) (lf 13758931085) (lf 13758931085)) (lf 16980590780)) (node (node (lf 12013707411) (lf 1080987063388209180) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1022407285433204758) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384967) (lf 6936804516513626652694) (lf 14564384967) (lf 14564384967)) (lf 3260711)) (node (node (lf 33537319477275) (lf 1135039055815114782) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559979) (lf 1022420481854636088) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 855771897110446112) (lf 1876195) (lf 1876195)) (lf 3359079))) (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 136353133035596) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 5534689832924518449166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811091)) (node (node (lf 112711552835723) (lf 100059182252060) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780697969082534) (lf 9372081032898448162936) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1712209) (lf 720657311219318804) (lf 1712209) (lf 1712209)) (lf 1729451534465302624)) (node (node (lf 12147925139) (lf 1144008871808172062) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 1022421579353014298) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384969) (lf 7969714100451206758426) (lf 14564384969) (lf 14564384969)) (lf 3473719)) (node (node (lf 34636831121423) (lf 139649520484396) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504349) (lf 1022435875420307518) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503999142) (lf 7010591501604692099110) (lf 15503999142) (lf 15503999142)) (lf 3506547))) (node (node (node (lf 1237127) (lf 1089626) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 15033172058) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 5903651735997144842254) (lf 5973352521) (lf 5973352521)) (lf 7852564533)) (node (node (lf 783705509597364358) (lf 1035926877187244060) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030833321) (lf 1022431474018287628) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 846758100785922068) (lf 132505178579089) (lf 132505178579089)) (lf 3162383)) (node (node (lf 2214797335) (lf 13825064990) (lf 2214797335) (lf 2214797335)) (node (lf 855785096552530070) (lf 1022424878290599968) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1843405) (lf 7674692296060883664922) (lf 1843405) (lf 1843405)) (lf 3195205)) (node (node (lf 10625756950164884619280) (lf 8486322028001467220020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 138551150198956) (lf 5682263784414951669772) (lf 138551150198956) (lf 138551150198956)) (node (lf 892971) (lf 936856481612562500) (lf 892971) (lf 892971)) (lf 3506559))) (node (node (node (lf 1187973) (lf 16912539772) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 131956831289446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 7674566188674247294990) (lf 13758980291) (lf 13758980291)) (lf 2040024)) (node (node (lf 10805715087) (lf 15033171996) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 124804100063246) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 6789122477532624715798) (lf 14430134419) (lf 14430134419)) (lf 3490077)) (node (node (lf 12416458905) (lf 1008919572671741982) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 1022418281623388198) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288977) (lf 7305703374689027883040) (lf 6510288977) (lf 6510288977)) (lf 3178841)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 6125012663782550487052) (lf 140200551866551) (lf 140200551866551)) (lf 7584194605) (lf 139647037456412)))) (node (node (node (node (lf 1138821) (lf 963864887317676076) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 8855401027962940342330) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940559313576148996) (lf 7969741114352389636108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129454063665)) (node (node (lf 11476787339) (lf 1035953267681312868) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 8486529212276024311894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551622) (lf 7010456383720266088468) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114808510)) (node (node (lf 14161207443) (lf 1080989262411497500) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1022425977131155478) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 7969849206241004863510) (lf 14430134423) (lf 14430134423)) (lf 3457325)) (node (node (lf 18143888187405) (lf 8264961094718503436332) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399583387) (lf 1022431476971077688) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 7010510435711887654948) (lf 57731139018789) (lf 57731139018789)) (lf 3178857))) (node (node (node (lf 172037) (lf 1116992772206690358) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 123159127523406) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 6936642382528994508814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056419)) (node (node (lf 918828891447050372) (lf 125351036698652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 1022401787203895308) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 6789194534027151147028) (lf 62128917192783) (lf 62128917192783)) (lf 3416479)) (node (node (lf 47832447049751) (lf 1080962874132037662) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 936833391532834842) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043081) (lf 7969741122048971030554) (lf 136903762043081) (lf 136903762043081)) (lf 3309881)) (node (node (lf 34636696838159) (lf 102266258800686) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860061) (lf 1022435875822960708) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755045) (lf 7231979452087373643814) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 204817) (lf 15033171975) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 16912449626) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 7010456380421731205134) (lf 14027399367) (lf 14027399367)) (lf 8523800663)) (node (node (lf 1187857) (lf 12214255644) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1022399588314824718) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8265082710607389065360) (lf 6125012669280108625942) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3178773)) (node (node (lf 3825410069) (lf 15301640222) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 124805308022816) (lf 1515577) (lf 1515577)) (node (lf 16913268940) (lf 7969849208440028119066) (lf 16913268940) (lf 16913268940)) (lf 3211591)) (node (node (lf 15033704600) (lf 123157382692916) (lf 15033704600) (lf 15033704600)) (node (lf 34638576148527) (lf 6789068428839538032652) (lf 34638576148527) (lf 34638576148527)) (lf 811051) (lf 9059942428))) (node (node (node (lf 1253521) (lf 17046757502) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 136355548954736) (lf 103915460059301) (lf 103915460059301)) (node (lf 927853687049044106) (lf 6936768483318561112078) (lf 927853687049044106) (lf 927853687049044106)) (lf 16711876792)) (node (node (lf 11879456909) (lf 16643981340) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1022408384810631188) (lf 12550824099) (lf 12550824099)) (node (lf 1728661) (lf 7305631311597431685142) (lf 1728661) (lf 1728661)) (lf 3522847)) (node (node (lf 32437673631771) (lf 1026938369496236062) (lf 32437673631771) (lf 32437673631771)) (node (lf 1116994424628740264) (lf 1130507971215212582) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843417) (lf 6936804522011184791584) (lf 1843417) (lf 1843417)) (lf 3342681)) (node (node (lf 88253503491431971867082756) (lf 9150548930943806783542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298414) (lf 7010456379322219577356) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 8389501005) (lf 100064618266654)))) (node (node (node (node (lf 1138823) (lf 1144008872412823596) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 9298167921729048674362) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 792710507210866700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16174940336)) (node (node (lf 7453250302387237781643) (lf 1144039658604183652) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 9150666047623862812768) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 6125039689778361270292) (lf 114912858300559) (lf 114912858300559)) (lf 8523817073)) (node (node (lf 1220629) (lf 1117019159478976540) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1022405086678351898) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 6125039693076896153626) (lf 53332287348809) (lf 53332287348809)) (lf 3244337)) (node (node (lf 10478020867438799962124) (lf 117659287601196) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 102816351084699) (lf 1022424880169648188) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369781412) (lf 792723701350400036) (lf 15369781412) (lf 15369781412)) (lf 3359083))) (node (node (node (lf 1220741) (lf 1116994971229945914) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 139651802185806) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 6493929531958414721038) (lf 1646665) (lf 1646665)) (lf 1859763)) (node (node (lf 43432789811215) (lf 918828887084204060) (lf 43432789811215) (lf 43432789811215)) (node (lf 91882494582086001678942224) (lf 792710506875322380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 792714905257377812) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3211529)) (node (node (lf 84023517546408279848181766) (lf 12482723870) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 1022407286104293408) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711884953) (lf 7674638252865355120666) (lf 16711884953) (lf 16711884953)) (lf 3440955)) (node (node (lf 1318945) (lf 11677679662) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 124807858159686) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500755017) (lf 7674728336952530599984) (lf 66527500755017) (lf 66527500755017)) (lf 3416479))) (node (node (node (lf 598041) (lf 15301927012) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 131956428636256) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 693632414920163342) (lf 14564335817) (lf 14564335817)) (lf 7986667575)) (node (node (lf 5435957263) (lf 1008908577555300380) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 1022408384407977998) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7010456384819777716246) (lf 1728595) (lf 1728595)) (lf 3293461)) (node (node (lf 5973155865) (lf 16912449566) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750364184) (lf 1022420480512458788) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 17114521807) (lf 6494001599448057430048) (lf 17114521807) (lf 17114521807)) (lf 3375437)) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 7674512144379207122956) (lf 69823216705583) (lf 69823216705583)) (lf 1859755) (lf 117656804573212))) (node (node (node (lf 1646745) (lf 1008923973335646294) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 139654620758136) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 7010609502809062080526) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1007707)) (node (node (lf 14027202705) (lf 1008918473160097820) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 1022421578950361108) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761350267028) (lf 6936714444521079078934) (lf 118761350267028) (lf 118761350267028)) (lf 3277089)) (node (node (lf 102264984453258) (lf 131948912263198) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 1022435873809694758) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 7010609512704666730528) (lf 15101272225) (lf 15101272225)) (lf 3473755)) (node (node (lf 99517413531813) (lf 112162668904506) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196298414) (lf 6051252709085342334988) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 7584211023) (lf 112159246352414))))) (node (node (node (node (node (lf 548869) (lf 136348502523934) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 7010483400919983849484) (lf 13624729795) (lf 13624729795)) (lf 8523735119)) (node (node (lf 1812045835) (lf 1026943869403299936) (lf 1812045835) (lf 1812045835)) (node (lf 846771849111306380) (lf 8855401037858544992332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432133) (lf 7010438369321756573716) (lf 14027432133) (lf 14027432133)) (lf 2072701)) (node (node (lf 1812127763) (lf 139646433181724) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 124804502716436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 7674638250666331865110) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162407)) (node (node (lf 102264984453258) (lf 1080989262411497502) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 1022431476434206768) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622460577) (lf 7305766425083811184672) (lf 123709622460577) (lf 123709622460577)) (lf 3375461))) (node (node (node (lf 1335435) (lf 12080701492) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 123158993305676) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 7969840193544191967244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 958515)) (node (node (lf 42334217805837) (lf 1135039056553410672) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 9372063007504822370404) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197967) (lf 7231844334202947633172) (lf 13893197967) (lf 13893197967)) (lf 8389533793)) (node (node (lf 10182836929063844724740) (lf 1008900880973791262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163456660) (lf 1022418280818081818) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103972048137830297584074776) (lf 7231844337501482516506) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3473717)) (node (node (lf 34636831121435) (lf 131952938975276) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227823600260169882) (lf 138001326604348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 6936768496512700645414) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023))) (node (node (node (lf 319495) (lf 13825531982) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 136353804124246) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 7305586271203111387150) (lf 5436416069) (lf 5436416069)) (lf 8121131061)) (node (node (lf 81605370723237347941498886) (lf 1116988373152940060) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 1022421578413490188) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 7010609506107596963860) (lf 132505178595473) (lf 132505178595473)) (lf 3195149)) (node (node (lf 963870385950048390) (lf 1135009369000722462) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 1130506871300915232) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558312547386998810) (lf 7674674281662374150170) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3309887)) (node (node (lf 53328528777233) (lf 139649654702126) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916332548268) (lf 5903597691702104670220) (lf 103916332548268) (lf 103916332548268)) (node (lf 108807751488355205353373736) (lf 7969930291925018607676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359103))) (node (node (node (lf 1253511) (lf 16644087928) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 131956697071716) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 7010483402019495477262) (lf 6107521091) (lf 6107521091)) (lf 8120901689)) (node (node (lf 5436088337) (lf 13825064988) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 1022425976594284558) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 693636812966674454) (lf 1728707) (lf 1728707)) (lf 3293463)) (node (node (lf 10805780629) (lf 1117004865827602462) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974297) (lf 1022435873675477028) (lf 101717107974297) (lf 101717107974297)) (node (lf 139653010866382) (lf 6936768493214165762080) (lf 139653010866382) (lf 139653010866382)) (lf 3260753)) (node (node (lf 11476983971) (lf 112162400469046) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 6124994649384040972300) (lf 69823216607263) (lf 69823216607263)) (lf 7584194661) (lf 131948911755271)))) (node (node (node (node (lf 286739) (lf 810742494416699399) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 139650460008506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 720652913172807692) (lf 55530505183301) (lf 55530505183301)) (lf 7584210993)) (node (node (lf 11476770955) (lf 1135030260460388448) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 9150611993433217990732) (lf 26941189316623) (lf 26941189316623)) (node (lf 936861435992506508) (lf 6493947549655459119124) (lf 936861435992506508) (lf 936861435992506508)) (lf 2089087)) (node (node (lf 14161191059) (lf 1117015860944044060) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1022408384944848918) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384919) (lf 828744801788035094) (lf 14564384919) (lf 14564384919)) (lf 3309863)) (node (node (lf 15944730714125) (lf 95669054717996) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 1022421581366280248) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 936836690403262496) (lf 1892579) (lf 1892579)) (lf 3408231))) (node (node (node (lf 1597603) (lf 918834388602028086) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 138552156323916) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 5682263785514463297550) (lf 118211393167559) (lf 118211393167559)) (lf 811059)) (node (node (lf 774698310208405636) (lf 102258473943068) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792729753094504590) (lf 1022395190134030348) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 53331750412365) (lf 6936714443421567451156) (lf 53331750412365) (lf 53331750412365)) (lf 3162371)) (node (node (lf 12147957909) (lf 11677319198) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 1130507970409906202) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 720660609754202138) (lf 16711885015) (lf 16711885015)) (lf 3178809)) (node (node (lf 17044242358287) (lf 9298167914032467279916) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 124807321288766) (lf 68723570860085) (lf 68723570860085)) (node (lf 127008761233574) (lf 7231952430489609371686) (lf 127008761233574) (lf 127008761233574)) (lf 3252619))) (node (node (node (lf 1368199) (lf 1106010) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 15301640282) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 6493947546356924235790) (lf 7047094345) (lf 7047094345)) (lf 8121147479)) (node (node (lf 927820697673220230) (lf 1116991671687872540) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 1022435872064864268) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 7969930269934786052116) (lf 132506252353737) (lf 132506252353737)) (lf 3211535)) (node (node (lf 3825410071) (lf 14362001438) (lf 3825410071) (lf 3825410071)) (node (lf 828762948696850582) (lf 1022425977802244128) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2072801) (lf 7969840201240773361690) (lf 2072801) (lf 2072801)) (lf 3260741)) (node (node (lf 10625756950164750401552) (lf 9150404814656219037748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 5903624713299868942348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909387) (lf 972885278631592004) (lf 909387) (lf 909387)) (lf 3539327))) (node (node (node (lf 1253509) (lf 17046683653) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 136354877866086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 7969714093854136991758) (lf 13758980235) (lf 13758980235)) (lf 2039992)) (node (node (lf 11879456911) (lf 15301640220) (lf 11879456911) (lf 11879456911)) (node (lf 12550856883) (lf 1022401787740766228) (lf 12550856883) (lf 12550856883)) (node (lf 1777875) (lf 6936696430122569564182) (lf 1777875) (lf 1777875)) (lf 3522845)) (node (node (lf 14563942553) (lf 1035941170838618142) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280873) (lf 1022420480646676518) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287299617) (lf 7674638256163890004000) (lf 53332287299617) (lf 53332287299617)) (lf 3227993)) (node (node (lf 55528894275619) (lf 136351656640566) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866543) (lf 6493947545257412608012) (lf 140200551866543) (lf 140200551866543)) (lf 8389501029) (lf 94567060045854)))) (node (node (node (node (lf 1204357) (lf 94567060422700) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 1008908577555562554) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512800755716) (lf 6789194529629104635916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7583965233)) (node (node (lf 13624270987) (lf 1080989263955099748) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8486529217773582450784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551566) (lf 7674539170375017906196) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523849849)) (node (node (lf 12013756563) (lf 1117018059967332380) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 1022431474689376278) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 7969930271034297679894) (lf 14430036119) (lf 14430036119)) (lf 3506477)) (node (node (lf 33537319477269) (lf 102266124582956) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911276715) (lf 972878681226281016) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280644) (lf 6789194542823244169252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211625))) (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 131955220676686) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 7010429358823966933006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056403)) (node (node (lf 918828891648401540) (lf 136347495153692) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688749) (lf 1022405085738827788) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 6936768486617095995412) (lf 62128917192781) (lf 62128917192781)) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 12214255646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 1022431474957811738) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043033) (lf 6789194537325686030362) (lf 136903762043033) (lf 136903762043033)) (lf 3326265)) (node (node (lf 10551816850933027127318) (lf 112161863598126) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 33538661785629) (lf 124807723941956) (lf 33538661785629) (lf 33538661785629)) (node (lf 57731273498697) (lf 936839988938145830) (lf 57731273498697) (lf 57731273498697)) (lf 3219847))) (node (node (node (lf 335889) (lf 15033491552) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 17046683738) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 7231817309306648477710) (lf 14564270279) (lf 14564270279)) (lf 8523800631)) (node (node (lf 1140973581) (lf 1116992771199516700) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328720) (lf 1022401787338113038) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906966672) (lf 6493947550754970746902) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195157)) (node (node (lf 5972893717) (lf 15435874334) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 1022408385884373028) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101255887) (lf 7969930273233320935450) (lf 15101255887) (lf 15101255887)) (lf 3260743)) (node (node (lf 15033704592) (lf 126455917625396) (lf 15033704592) (lf 15033704592)) (node (lf 34638576148511) (lf 6936642381429482881036) (lf 34638576148511) (lf 34638576148511)) (lf 614443) (lf 98959536390151))) (node (node (node (lf 1384593) (lf 1117004866834595916) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 138554572243056) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 7674638246268285353998) (lf 1679437) (lf 1679437)) (lf 2056315)) (node (node (lf 14026940557) (lf 16912449564) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1022413882368851988) (lf 12550824083) (lf 12550824083)) (node (lf 1777861) (lf 7674566193072293806102) (lf 1777861) (lf 1777861)) (lf 3178785)) (node (node (lf 50029859676187) (lf 1135024762163740702) (lf 50029859676187) (lf 50029859676187)) (node (lf 1116994424628740248) (lf 1022424878693253158) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843409) (lf 7010591498306157215776) (lf 1843409) (lf 1843409)) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 8486529194683838267446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 7674539165976971395084) (lf 139650796044470) (lf 139650796044470)) (lf 8389500973) (lf 102263641554974)))) (node (node (node (node (lf 1204359) (lf 11678031918) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9298239979323086733370) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 6936804511016068513804) (lf 1630279) (lf 1630279)) (lf 16174940336)) (node (node (lf 1155085) (lf 1144039658738401380) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9298240000213807661152) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448519) (lf 6493974571253223391252) (lf 14027448519) (lf 14027448519)) (lf 8523817057)) (node (node (lf 29139004465171) (lf 1117024657037197340) (lf 29139004465171) (lf 29139004465171)) (node (lf 846777897163571364) (lf 1130491477735243802) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769431) (lf 6493974574551758274586) (lf 66526963769431) (lf 66526963769431)) (lf 3260721)) (node (node (lf 10478020865789331144716) (lf 11543461932) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150620029098) (lf 1130512370738184252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 125909249589412) (lf 6936804524210208047140) (lf 125909249589412) (lf 125909249589412)) (lf 3457387))) (node (node (node (lf 1351813) (lf 1144016568994218042) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 14362034262) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 6789077437138304417806) (lf 4899528773) (lf 4899528773)) (lf 1728691)) (node (node (lf 43433863553039) (lf 1008900880973791260) (lf 43433863553039) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 1022413881831981068) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595533) (lf 6936804515414115024916) (lf 132505178595533) (lf 132505178595533)) (lf 3227913)) (node (node (lf 819738705199775878) (lf 1008908577555300382) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091751) (lf 1022408385615937568) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930329) (lf 7969786158045244817434) (lf 136904298930329) (lf 136904298930329)) (lf 3473723)) (node (node (lf 18144022470681) (lf 123156980039726) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 1022435876628267088) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642341) (lf 936845486496284720) (lf 66528037642341) (lf 66528037642341)) (lf 3441021))) (node (node (node (lf 598057) (lf 15436128358) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 136354475212896) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 6125039686479826386958) (lf 1663051) (lf 1663051)) (lf 2039929)) (node (node (lf 2214731789) (lf 1026922976333217820) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1022413881966198798) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 7231817313704694988822) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 10268893333) (lf 17046683678) (lf 10268893333) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 1022421580024102948) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139653010866382) (lf 7010510433512864399392) (lf 139653010866382) (lf 139653010866382)) (lf 3457357)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705567) (lf 7969660049559096819724) (lf 69823216705567) (lf 69823216705567)) (lf 2056395) (lf 123151744991239))) (node (node (node (lf 1646761) (lf 1080981567373705302) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 139654889193596) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 7969930266636251168782) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1007675)) (node (node (lf 7674638256168252850316) (lf 1008919572671741980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 1022424877485293588) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 6936723451720333836310) (lf 1761367) (lf 1761367)) (lf 3178789)) (node (node (lf 10403070090) (lf 136347495645214) (lf 10403070090) (lf 10403070090)) (node (lf 34638710399003) (lf 124805710676006) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101206689) (lf 7674692299359418548256) (lf 15101206689) (lf 15101206689)) (lf 3490139)) (node (node (lf 125906229502117) (lf 113262180548666) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 6125039685380314759180) (lf 1597507) (lf 1597507)) (lf 7584210991) (lf 113258757996574))))) (node (node (node (node (node (lf 155655) (lf 138547525812254) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 7231844329804901122060) (lf 14161600707) (lf 14161600707)) (lf 8523735087)) (node (node (lf 1812062219) (lf 1035951068658057312) (lf 1812062219) (lf 1812062219)) (node (lf 846773498580074636) (lf 9371909871923351961676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 7969669061156398088212) (lf 114912724033677) (lf 114912724033677)) (lf 8389566525)) (node (node (lf 10134659219) (lf 1026943867054456860) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1022401787874983958) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384979) (lf 7969786155846221561878) (lf 14564384979) (lf 14564384979)) (lf 3211559)) (node (node (lf 18143888236565) (lf 1117018059967332382) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124557991190806554) (lf 1022435874480783408) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 7674701306558673305632) (lf 827491) (lf 827491)) (lf 3424613))) (node (node (node (lf 1597579) (lf 1144013270459334708) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 126457528238156) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 7969930265536739541004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 1144046255808168048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 9372063014101892137072) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893165199) (lf 7674566191972782178324) (lf 13893165199) (lf 13893165199)) (lf 8121098337)) (node (node (lf 10182836931262867980292) (lf 1080958476085461022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 1022420479841370138) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987383320) (lf 7305631313796454940698) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3506485)) (node (node (lf 18144022421519) (lf 136350985551916) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 1022424880303865918) (lf 1548349) (lf 1548349)) (node (lf 108203214782563297027211302) (lf 792724800862027814) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359091))) (node (node (node (lf 581639) (lf 14362386518) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 7674521152677973508110) (lf 5973286981) (lf 5973286981)) (lf 8389566565)) (node (node (lf 113811198713999) (lf 12080021532) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849705) (lf 1022424876948422668) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579145) (lf 7674692292762348781588) (lf 132505178579145) (lf 132505178579145)) (lf 3244301)) (node (node (lf 1253401) (lf 1144016568389681182) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1022421579755667488) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 7010609509406131847194) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 6863008549512073887796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1135011022429913260) (lf 6493893502061884063756) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909421) (lf 7969930293024530235454) (lf 909421) (lf 909421)) (lf 3383707))) (node (node (node (lf 1384583) (lf 16644104312) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 136354743648356) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521035) (lf 7231844330904412749838) (lf 6107521035) (lf 6107521035)) (lf 66527500640313)) (node (node (lf 5436219409) (lf 14362001436) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1022431474152505358) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 6125039690877872898070) (lf 1728659) (lf 1728659)) (lf 3326231)) (node (node (lf 12416393365) (lf 1135019264605519902) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297269) (lf 124805576458276) (lf 136901614297269) (lf 136901614297269)) (node (lf 17047404750) (lf 7010555469509138186272) (lf 17047404750) (lf 17047404750)) (lf 3342673)) (node (node (lf 12013854883) (lf 12214550582) (lf 12013854883) (lf 12013854883)) (node (lf 11732696719070564040734) (lf 7010438364923710062604) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 8389533805) (lf 136348502523932)))) (node (node (node (node (lf 548899) (lf 11543814188) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 918836584605384762) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 6936714439023520940044) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584161873)) (node (node (lf 13624254603) (lf 1144037459715145824) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 8855473095452583051340) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 6789095454835348815892) (lf 1695823) (lf 1695823)) (lf 8523800687)) (node (node (lf 10403111059) (lf 1135030259721961500) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 1022418280549646358) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 7010609507207108591638) (lf 119311441649815) (lf 119311441649815)) (lf 3375405)) (node (node (lf 33537051025429) (lf 98967589650476) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648939) (lf 1022424879901212728) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859779) (lf 6789149506826970382372) (lf 1859779) (lf 1859779)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 1008906381149601846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 139651667968076) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 5903624714399380570126) (lf 118211393151171) (lf 118211393151171)) (lf 679987)) (node (node (lf 918813498284261508) (lf 245788) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855780697969082510) (lf 1022398488668962828) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 62127843434573) (lf 7231862348601457147924) (lf 62127843434573) (lf 62127843434573)) (lf 3195139)) (node (node (lf 810731505810817156) (lf 837768490630152222) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 1022424877887946778) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 7010501423015074758682) (lf 14564384921) (lf 14564384921)) (lf 3227961)) (node (node (lf 34636696870935) (lf 98967723868206) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064438813) (lf 1022425980218163268) (lf 33539064438813) (lf 33539064438813)) (node (lf 127008761233574) (lf 828753597881057318) (lf 127008761233574) (lf 127008761233574)) (lf 3424633))) (node (node (node (lf 1630343) (lf 15033171973) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 16107044954) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 6789095451536813932558) (lf 7047159881) (lf 7047159881)) (lf 8121147447)) (node (node (lf 927837190414786694) (lf 1135006070465789980) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 124803965845516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132506252353681) (lf 936830093333495828) (lf 132506252353681) (lf 132506252353681)) (lf 3244303)) (node (node (lf 5972893719) (lf 737310) (lf 5972893719) (lf 5972893719)) (node (lf 855785096552431766) (lf 1022431475360464928) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16980385997) (lf 846761399320805402) (lf 16980385997) (lf 16980385997)) (lf 3293509)) (node (node (lf 10805772432) (lf 102266661453876) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 6124985642184786214924) (lf 138551150149804) (lf 138551150149804)) (node (lf 909355) (lf 972891875701358672) (lf 909355) (lf 909355)) (lf 3178881))) (node (node (node (lf 1384581) (lf 17046741118) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 138553901154406) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 720654012684435470) (lf 13893198019) (lf 13893198019)) (lf 16711876792)) (node (node (lf 14026940559) (lf 15435874332) (lf 14026940559) (lf 14026940559)) (node (lf 12282388643) (lf 1022405086275698708) (lf 12282388643) (lf 12282388643)) (node (lf 14564352149) (lf 7010483406417541988374) (lf 14564352149) (lf 14564352149)) (lf 3408159)) (node (node (lf 14564139161) (lf 1080977167783411742) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 1130506871703568422) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510288929) (lf 7969786161343779700768) (lf 6510288929) (lf 6510288929)) (lf 3277145)) (node (node (lf 55528357437477) (lf 138550679928886) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551833775) (lf 6789095450437302304780) (lf 140200551833775) (lf 140200551833775)) (lf 7315693645) (lf 95666571690014)))) (node (node (node (node (lf 1335429) (lf 1035922481355735084) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 1135009369000984634) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758931139) (lf 6936768482219049484300) (lf 13758931139) (lf 13758931139)) (lf 1974480)) (node (node (lf 11476885643) (lf 1117018059967332357) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 8855464099248444571744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920480632667160590) (lf 7969687075554907602964) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523849841)) (node (node (lf 14161240211) (lf 1144039658134208540) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1022435872735952918) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 936831192845123606) (lf 972895731106496662) (lf 972895731106496662)) (lf 3457327)) (node (node (lf 33537319477261) (lf 8264979109117012951084) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276699) (lf 1022435875017654328) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 6936768495413189017636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260777))) (node (node (node (lf 565253) (lf 12483354682) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 136353267253326) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 5682272792713718054926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056371)) (node (node (lf 1171471) (lf 139646432690204) (lf 1171471) (lf 1171471)) (node (lf 11215841098488869093392) (lf 1022407284762116108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 7674638249566820237332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 1116992771199516702) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 1022435873004388378) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 6936768489915630878746) (lf 16711950553) (lf 16711950553)) (lf 3359035)) (node (node (lf 10551816850933027127310) (lf 113261375242286) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570810925) (lf 1022431477910601798) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 7969822198936891752496) (lf 66528037642343) (lf 66528037642343)) (lf 3375485))) (node (node (node (lf 598033) (lf 15301910628) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 125359358771296) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 7305604285601620901902) (lf 14027399365) (lf 14027399365)) (lf 7986798679)) (node (node (lf 2214731791) (lf 1144014369366392860) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026295952) (lf 1022405085873045518) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906933904) (lf 6789095455934860443670) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3227925)) (node (node (lf 3825475609) (lf 16107044894) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 1022413883442593828) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114603735) (lf 936833391868379162) (lf 17114603735) (lf 17114603735)) (lf 3293511)) (node (node (lf 123156108083344) (lf 131953475846196) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 7010429357724455305228) (lf 69823216705591) (lf 69823216705591)) (lf 109412288176133264657432618) (lf 1089564))) (node (node (node (lf 1646737) (lf 1144026464598868044) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 139654083887216) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 7969786151448175050766) (lf 44535388872717) (lf 44535388872717)) (lf 1024123)) (node (node (lf 11879587985) (lf 17046683676) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 1022418280415428628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777813) (lf 7969714098252183502870) (lf 1777813) (lf 1777813)) (lf 3211553)) (node (node (lf 50031738724379) (lf 1144031961552699422) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424628641944) (lf 1022425978204897318) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843361) (lf 7674674284960909033504) (lf 1843361) (lf 1843361)) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 9150611981338590085174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 7969687071156861091852) (lf 139650796044462) (lf 139650796044462)) (lf 7315497005) (lf 1089566)))) (node (node (node (node (lf 1335431) (lf 11678048302) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 9298276008120105762874) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 7010591487311040937996) (lf 47834058006599) (lf 47834058006599)) (lf 16174940336)) (node (node (lf 42333143932939) (lf 1080990363466727526) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155303) (lf 9372026976508780085344) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 6789122476433113088020) (lf 114912858267791) (lf 114912858267791)) (lf 8523751521)) (node (node (lf 29139004497941) (lf 1135039055815114780) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571348) (lf 1022407285701640218) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526963769417) (lf 6789122479731647971354) (lf 66526963769417) (lf 66526963769417)) (lf 3309873)) (node (node (lf 10478020867438799912972) (lf 123156845821996) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227824150620029082) (lf 1022431477239513148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 828752498369429540) (lf 1892455) (lf 1892455)) (lf 3506539))) (node (node (node (lf 1613957) (lf 13691297868) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 123159664394326) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 6936651389728249266190) (lf 5436416071) (lf 5436416071)) (lf 137454121795762)) (node (node (lf 43433863667727) (lf 1080958476085461020) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124826914660876304) (lf 1022418279878557708) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858316945) (lf 7674674278363839266836) (lf 114912858316945) (lf 114912858316945)) (lf 3260681)) (node (node (lf 963853893275631750) (lf 1026922976333217822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091735) (lf 1022413883174158368) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843141784) (lf 792718203792261146) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3506491)) (node (node (lf 18144022470673) (lf 131953073193006) (lf 18144022470673) (lf 18144022470673)) (node (lf 139100906021045) (lf 124808529248336) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500738633) (lf 7010609525898806263864) (lf 66527500738633) (lf 66527500738633)) (lf 3473789))) (node (node (node (lf 79791760605869320014184452) (lf 15436144742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 138553498501216) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 6493974567954688507918) (lf 5302231115) (lf 5302231115)) (lf 8121131097)) (node (node (lf 3288473613) (lf 1080966172666970140) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1022418280012775438) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 7305604289999667413014) (lf 6107586627) (lf 6107586627)) (lf 3211543)) (node (node (lf 10805780631) (lf 927853678659469342) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 1022424878559035428) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15034138830) (lf 7674593220167616217120) (lf 15034138830) (lf 15034138830)) (lf 3440975)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (node (lf 34638307647519) (lf 666609717644263436) (lf 34638307647519) (lf 34638307647519)) (lf 2056363) (lf 125353251864604))) (node (node (node (lf 7379454317793767374980) (lf 1135024762902249558) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846773498580123812) (lf 7896134317226884448332) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432139) (lf 5682272796012252938260) (lf 14027432139) (lf 14027432139)) (lf 2072827)) (node (node (lf 1204243) (lf 1080977167783411740) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1022425976996937748) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7305658333195195957270) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 12483518610) (lf 138546787336222) (lf 12483518610) (lf 12483518610)) (node (lf 94905178124558541550665770) (lf 1022418282294476848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272273) (lf 7969840204539308245024) (lf 15101272273) (lf 15101272273)) (lf 3539291)) (node (node (lf 6641602578041397330052) (lf 117660227125306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 6493974566855176880140) (lf 4765294659) (lf 4765294659)) (lf 8523735143) (lf 117656804573214))))) (node (node (node (node (node (lf 155659) (lf 139646903238686) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 136351925076026) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 7674566187574735667212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449731119)) (node (node (lf 9597722763) (lf 1080987063388209157) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8486529206778466173004) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 5903651739295679725588) (lf 14027432077) (lf 14027432077)) (lf 14020088513050675347516)) (node (node (lf 10403094675) (lf 1035951066443415580) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 1022405086409916438) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 792716004769005590) (lf 119311441748119) (lf 119311441748119)) (lf 3227943)) (node (node (lf 18143888236557) (lf 1135032458745249822) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559987) (lf 124806381764656) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 7969849211738563002400) (lf 843875) (lf 843875)) (lf 3457381))) (node (node (node (lf 1335443) (lf 12214902838) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 131955086458956) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 936825695286984716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 974899)) (node (node (lf 81000833945388945089052676) (lf 1135043454599921784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 9372081028500401651824) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 7969714097152671875092) (lf 936862535504150670) (lf 936862535504150670)) (lf 1729451534465302640)) (node (node (lf 10182836931263069331460) (lf 1116987273641295902) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638441930791) (lf 1130506870898262042) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272279) (lf 7674566195271317061658) (lf 15101272279) (lf 15101272279)) (lf 3424567)) (node (node (lf 34636831121431) (lf 138550008840236) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504365) (lf 1022431477373730878) (lf 33539064504365) (lf 33539064504365)) (node (lf 15503999174) (lf 6936804525309719674918) (lf 15503999174) (lf 15503999174)) (lf 3424627))) (node (node (node (lf 1171591) (lf 14362402902) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 139652339056726) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 675618016410648590) (lf 7047028805) (lf 7047028805)) (lf 8389566517)) (node (node (lf 113811198697611) (lf 1008905279020367900) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849681) (lf 1022425976460066828) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353741) (lf 7969840197942238478356) (lf 132506252353741) (lf 132506252353741)) (lf 3293453)) (node (node (lf 1677910037) (lf 13690830878) (lf 1677910037) (lf 1677910037)) (node (lf 855785096552530086) (lf 1130507970812559392) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765696388194831515674) (lf 7305757414586021543962) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3547567)) (node (node (lf 87046200935750735069642768) (lf 100067638165556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 138551150198964) (lf 7674485122781442850828) (lf 138551150198964) (lf 138551150198964)) (node (lf 893003) (lf 7969930296323065118788) (lf 893003) (lf 893003)) (lf 3408255))) (node (node (node (lf 1646727) (lf 16912523388) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 139653278580836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 7305631307199385174030) (lf 13893214411) (lf 13893214411)) (lf 113643491687329514818043960)) (node (node (lf 9731956877) (lf 737308) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 1022435872199081998) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 6493974572352735019030) (lf 14430134467) (lf 14430134467)) (lf 3375389)) (node (node (lf 14563877013) (lf 1144026463994478622) (lf 14563877013) (lf 14563877013)) (node (lf 136901614297257) (lf 1022413883576811558) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 7231916398394055458848) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 123157516910646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309487) (lf 5903651734897633214476) (lf 105015911309487) (lf 105015911309487)) (lf 7584194637) (lf 139646903238684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543830572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8265105217603160948794) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 7010510422517748121612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584161841)) (node (node (lf 10403045515) (lf 1035953267547095140) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 9150621000632472748108) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 6936669407425293664276) (lf 44535523106831) (lf 44535523106831)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 1035953265466703900) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 1022424877619511318) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 7674701301061115166742) (lf 14430134471) (lf 14430134471)) (lf 3440941)) (node (node (lf 33537051025421) (lf 100067101294636) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648923) (lf 1022425979412856888) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 6936723459416915230756) (lf 1859747) (lf 1859747)) (lf 3457383))) (node (node (node (lf 106501) (lf 1035927978913873974) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 13825163342) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 6493920524759159963662) (lf 127008023109831) (lf 127008023109831)) (lf 111830139851395718072385586)) (node (node (lf 7527046280383705464964) (lf 123151745007644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 1022399588180606988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523155985) (lf 7010510426915794632724) (lf 44535523155985) (lf 44535523155985)) (lf 3326211)) (node (node (lf 1237015) (lf 12080021534) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1022425977399590938) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 7010510430214329516058) (lf 136904298930391) (lf 136904298930391)) (lf 3277113)) (node (node (lf 34636696870927) (lf 100067235512366) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 1022431477776384068) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243941) (lf 7010609516003201613862) (lf 62129454243941) (lf 62129454243941)) (lf 3449251))) (node (node (node (lf 139271) (lf 15033475168) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 16643981402) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 6936669404126758780942) (lf 13490512069) (lf 13490512069)) (lf 8523800679)) (node (node (lf 927837190347636870) (lf 837769590141796380) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026328744) (lf 1022398488803180558) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855446076609906966728) (lf 5903651740395191353366) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3260687)) (node (node (lf 2214797333) (lf 15033171998) (lf 2214797333) (lf 2214797333)) (node (lf 855784546461073558) (lf 1022435873407041568) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2072781) (lf 7674701303260138422298) (lf 2072781) (lf 2072781)) (lf 3162439)) (node (node (lf 123156108083344) (lf 12080332852) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 6493920523659648335884) (lf 1564735) (lf 1564735)) (lf 811083) (lf 3342721))) (node (node (node (lf 1646725) (lf 17046683655) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 139653412798566) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 6936723447322287325198) (lf 13893197963) (lf 13893197963)) (lf 16711876792)) (node (node (lf 10805715085) (lf 16107044892) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 1022407285298987028) (lf 12282388627) (lf 12282388627)) (node (lf 1728709) (lf 7231844335302459260950) (lf 1728709) (lf 1728709)) (lf 3490079)) (node (node (lf 1269787) (lf 1135020364117164062) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 1022421580158320678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510223393) (lf 792721502327144480) (lf 6510223393) (lf 6510223393)) (lf 3293529)) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015844192430) (lf 6936669403027247153164) (lf 105015844192430) (lf 105015844192430)) (lf 7315693613) (lf 98965106622494)))) (node (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1144016568389943354) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609413) (lf 7674638245168773726220) (lf 15369609413) (lf 15369609413)) (lf 1974448)) (node (node (lf 13624369291) (lf 1117018059967332359) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 8855473106447699329120) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448523) (lf 693635713455046676) (lf 14027448523) (lf 14027448523)) (lf 8523849825)) (node (node (lf 7748434236364146507923) (lf 1080990361923141660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 124804636934166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 6051252716781923729434) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 33537050976269) (lf 113261241024556) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911211163) (lf 124806918635576) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369781444) (lf 7674638258362913259556) (lf 15369781444) (lf 15369781444)) (lf 3309929))) (node (node (node (lf 1155205) (lf 102263641817146) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 138552290541646) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 5903633721598635327502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859795)) (node (node (lf 25840603766799) (lf 11543085084) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124826914795126824) (lf 1022408384273760268) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 101553901350691461298454544) (lf 7969786154746709934100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 1135007169977434142) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 124804905369626) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 7010555466210603302938) (lf 16711885001) (lf 16711885001)) (lf 3391803)) (node (node (lf 10551816850382935736334) (lf 117659421818926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570810909) (lf 1022435875957178438) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243913) (lf 828759095439196208) (lf 62129454243913) (lf 62129454243913)) (lf 3391869))) (node (node (node (lf 335897) (lf 15301640199) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 126458870415456) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 7674539167076483022862) (lf 14564270277) (lf 14564270277)) (lf 7986798647)) (node (node (lf 3288473615) (lf 12482723868) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 1022407284896333838) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609772716176) (lf 6936669408524805292054) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3277077)) (node (node (lf 5972959257) (lf 16643981342) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 1022418281489170468) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114603727) (lf 7010501426313609642016) (lf 17114603727) (lf 17114603727)) (lf 3342663)) (node (node (lf 123156108083344) (lf 136351522422836) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 7231790286609372577804) (lf 34638576082975) (lf 34638576082975)) (lf 1859787) (lf 1105948))) (node (node (node (lf 1384601) (lf 1008919575289135182) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 138555109113976) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386436) (lf 828740403741523982) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1040507)) (node (node (lf 14027071633) (lf 927853678659469340) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1022420479438716948) (lf 1482805) (lf 1482805)) (node (lf 1613973) (lf 720658410730946582) (lf 1613973) (lf 1613973)) (lf 3244321)) (node (node (lf 50031738740763) (lf 123151745499166) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116994424494424216) (lf 1022431475763118118) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272273) (lf 7969822190140798730272) (lf 15101272273) (lf 15101272273)) (lf 3440987)) (node (node (lf 99517413499043) (lf 9150620988537844842550) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796011694) (lf 693631315408535564) (lf 139650796011694) (lf 139650796011694)) (lf 8523751535) (lf 1105950)))) (node (node (node (node (lf 1597575) (lf 1080959577141149742) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 113263388508236) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630687899719) (lf 7969822179145682452492) (lf 56630687899719) (lf 56630687899719)) (lf 958563)) (node (node (lf 24740957921293) (lf 1117019159478976517) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 9372081019704308629600) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448463) (lf 6936696429023057936404) (lf 14027448463) (lf 14027448463)) (lf 8389599345)) (node (node (lf 83417800140907063963435012) (lf 1135043453861691420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 1022408385213284378) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691792317210438467608) (lf 6936696432321592819738) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375413)) (node (node (lf 18144022454295) (lf 125355869110316) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150619963546) (lf 1022435875286089788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 7010609514903689986084) (lf 57731273252903) (lf 57731273252903)) (lf 3539307))) (node (node (node (lf 122887) (lf 13691314252) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 126458199326806) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 7010438366023221690382) (lf 5973286983) (lf 5973286983)) (lf 8389599349)) (node (node (lf 81604190059559036492267526) (lf 11677319196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526761) (lf 1022420478901846028) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178595529) (lf 7969822183543728963604) (lf 132505178595529) (lf 132505178595529)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 1080966172666970142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 1022418281220735008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558312547387064394) (lf 6936804518712649908250) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3522875)) (node (node (lf 53328528793629) (lf 136351119769646) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021037) (lf 124809066119256) (lf 139100906021037) (lf 139100906021037)) (node (lf 108807751456828358694338600) (lf 846777891995222072) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506557))) (node (node (node (lf 1106053) (lf 16107217008) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 139653010145376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 6789122473134578204686) (lf 6107537483) (lf 6107537483)) (lf 8121032793)) (node (node (lf 5435957261) (lf 1144016568389681180) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 1022421578547707918) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 7674539171474529533974) (lf 6107586579) (lf 6107586579)) (lf 3227927)) (node (node (lf 12416393367) (lf 1008918473160097822) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 1022425978070679588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17047486678) (lf 7969741125347505913888) (lf 17047486678) (lf 17047486678)) (lf 3457359)) (node (node (lf 11476967587) (lf 8264979114614571089974) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 5682272791614206427148) (lf 69823216672815) (lf 69823216672815)) (lf 1663147) (lf 125353386082332))) (node (node (node (lf 1138699) (lf 139647037456474) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 8855365009061525962828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 5903633724897170210836) (lf 114912724082829) (lf 114912724082829)) (lf 2089211)) (node (node (lf 1543675923) (lf 1035945568885194780) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 1022431474555158548) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788998) (lf 6936768487716607623190) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3260709)) (node (node (lf 12483518602) (lf 139646433181726) (lf 12483518602) (lf 12483518602)) (node (lf 94905178124558541550665754) (lf 1022420481317765168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272225) (lf 846764697855688736) (lf 15101272225) (lf 15101272225)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 12482986042) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 6789122472035066576908) (lf 13356277955) (lf 13356277955)) (lf 7449927759) (lf 9060433950))))))
set_option maxRecDepth 524288 in
private def p27182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21b2773c8670bd6191c33a86731dce1a44436881b1de220cc1d5824b05ba0f647744ef18bd619d4175825107460e6c0b783a51c32116c34387b50c7a1f1426c87730a8a2122777c3e30fe93a9626d85408ebf1e8c3af4ca3903618041e785eb0cea00dc01d825107d20a0c43683a51d4930065f78c010316347a5f7c18503222fba602c039006e00f46518c050316348a776c33b0cd53bae33485350a56157a773c3cf10ce17ac32386751dce20cc40d83ab04960b74774c37d0c43188439a4ee787d221b433485351d893b9601c803715f22b0c0c88b449dc701a401c803b05ca383418f4ee18b02075a76fc2f50c793b7633d824b07a20df22bfc57f1c713b6e1758e0d068d1e1e18087870f461c8a76cc2eb07ce0f341cd4785806e00ec161824d04fd1c3e3c287af0e1d3b5e38a873a9be337c43174ed5807200ec769c2e306ca0c7a768c58303ad3b3e0f78b589d9b08945bd4ead9d5a0172765c29b05420e8a764c4c10c2936ae12b83e7055d3636034806d05991e3601d803d1b1a36b42c88daa8ebb1e343d7875c9d8f0bac1a34ec58d2e213a761c7a30f0d3b0629a84f89d7f19fc34082a107e93af61f089dc8d771eac35d805c9d3712dc74d805c9d7724ac1ec89389d73106c2534ea180ba3a840f84eb782be01f275ac29d04353ace3b486db8f621b6a758ce870ef1072637b81c896db2db436f46d38f661b4a5b8cb7103953abe22285249d5b226c35c4eab8dee072a753c0ff026938ce15d835d0e5a1c62361ce330d85376e266807c8e4f1ebc3934ba38d020f225cdc6490f4f1ebc3d3862e8ed71eac3b546f38de61b263d886c896e31dac5b6c7ab0ded226e3d986c28ce73aac30b86150cd63a9c12180f90ce6219c434807c8ce719a433f867310da1a5c2bb884e8ce703e43358ea70c6238542d4824300fa013433f86730d0221c441a885d0bfa193c5b882c31136203c1e78249075e2db41e283651052376c7294b718cfe21c432785fd0d0220d4339881d07b2092c5b8836510460eac16e8ddb06f92dc633f88710d0220d440e83d907e220a41038b7096db2e8c5b6859f17353aae30a8ea988b219a2753c66902da19aa752c64f1c8b1a1c722868e9d4701740f98ea18dfa1ae274fc5250d7b017435e876c9d373a6c35d4e9d8ed63a6e3d587609d330b2c03e489b8bba385403e8047055d226644c889b00f93a5e076807c8ef705b403e417f8ca2136c2a0877b0f021cf43e483810b9a1a3a0bec17f004205f274ac2c30559151e1c08e910a8d3a4e1a78347021a057c09e4e658cfe3992748c73f0e8e1df2747c67f0d210cce32c83328ecf1ebc3b34e8d82da090c745c0f900f937de33d81751bed3a263a3873e9d0f1e8c3c74e538cf60f547294e858cf60b841e9837c9d0737bc3da4e818cf605dc2a14e7f81f2135c73ec07b05ad16962c385a49cf703ac065433382620cca73cc4210b4137b62fa80a31bd939de12183769ceb12ec2534e7389b614fa738c6f90f6f1af402e472d8f561cb2398c77f0e61140626d85008f371e6c2ea46b18d621eda737c2570bc139b63e287729cd701d403c81ce83a710bc0e94e4180ba39041af42d389c6139401642cf85a601cc1674e6988de11b40164e6788ce3862732c3eb0d21398e1f686909cc3162c2c7821a8f331a1c2ea87b50f8a1e62359c6b30ef5397e3dc877488d311ac234802c89a7134c3ba4e5d8b1a163c016475b8f461d6a72dc5e9095a117405184788b3316242cc4e459c8a1f0a72cc24b0521169621085a49caf03c416a4e558baa1de43d1879a9ca70b841be4e5184960b841c24e4f8a7e11e4726c7730f8a1d62725c16d06ed39266b28d01033e34da723c7731c8b1f143da47158f461c52721c35d00ba390639786bd8f421af271fc3ff086538f601d823903ba080271dc33d06dd38e607a81d69c6f012c11d829d043102ae01b8279015538d63698e338f661bd2085c0db0389042608581090c7938c6172839a9c5f0b8c1a44e2d80720b8c177812c9c57141431e4e298ad2184c25b4e2783ba07fa712c04d0806119c2184e23892e15dc2684e218b12163420c4e1f847608e413e4e1d8942100c2184e1b83c6097a70cc68104a2178270bc4670bc13856025823d00f9384e083812c9c2308cc1ab4e0f820e0594096450f8a1e18f2706c1690399382e30786131b15382613c82d69c0f19fc31e4e0584f637fa701c32106dd380607781cc9bff00dc05546fd8f661bf23a7c04b0e9d37ee11c8dfa9bfb05a40ea4dfb8096077410e474f843a005403e46b58f621d3a310c6b50f6a1a1a2e3c6750e6a1cf435a86b30f6a1dec2a085430c42171c3434df987ae02f40da4deb8cf6117c0ba8deb0d6a1cd43b98df7870618b42a24deb8dce1d646f581989beb0944141827d0742022407880ac8d1319f43444df38cee194c1f0868e9be31e9c3d787389bb7376c3474def8f8a1cd2269c6b10f8d133e267807509a537b6255845d08f1375e2fa8dd69bd715bc23c4de985ca0c826f3c5890b2d379636f87ab0d99378e0f482b104cd378622b86689bbf05dc1c24ddd83f6162420b859a9bb71f1c6ecc7b90e6d375e051826a86e70b741be437186e601dc1b84dd585c20e0a6e9c67902ee0e022d6c0a30331074e2c582170b5907460e8807103a5374622e84210921373e038807705ad) (q (ReplayFast.packedGroup 6 0x1d22355c7b10d551d063d887408e071ec4381462f8f5218ba360c7a50c5d17563cf85d48d7f1e742ea405d8d82017235cc6bf00b91ade35c805c8d5f1adc02e400f8d5e003a356c6ad001d1cfe39f87470f961a3a3bac3db02ee0dfc31686770702174c31385cd0d1e1f1c3dc87750a890df633d837c870b19ec1c2437f8cf60dfa1c1c67b07051a1e33a86868d1f19dc34745438cf2150a29fc6790a7d150633c85408a8b19e42a245958b0a165276cc0471db139ee0238e7a8ce719f43394e95849a3a52055c0f1015538fe0268e3e9c631a047184e1d809a3872713c2391c4d383e01c8e0e9c2700e470942198096086210dc04b04350876025821c8443012c1104435809a10d221bc04d086d10ce026843288630134218421f8096087a0ffc03b03fd0e8e34083a2816300dc05840ad806e02b20f3c58f03cd101e2c68406825b00e409640cf808e033a09ec049027904fe024813e828701240a1414180920502066c0470199032602380c88197011c06540af806e02ba059c037016504ee024813a8b57162c2d545a78b16169a0fec03b03f9080601d8200840700ec1014419807a10621cdc68107350e76340839c873f1a041cf43a18d020e822cdc5890b3512660238498993300ec64c4e6180963982710c03d1c413bde1d78ef182ee171c6e946ab8d56003a777c9bd040e29a2049c0c90122024c2f04db38c1e184c6d94ee994e6270415989a6880b10d42c684050c792f865f08c7f0316333a773c63d022e3b92273c5d904ba096c31e84e709d200b26e1cdc31af615a46be4dc38ade15b46e14ee58bb2175c04c8e5c9dc700a401084709db7125c2b984d0893303b424c8ed98126032a729c04700960aaa2d4c58b042e16a2722c5ef03de099a6f0c6010c9e1a3a6d8c58f0bb2080413f4d9f8a7219b2655c2cb0e690da61b48caa8b2f37842cb4d9b8a5619b26c8c4e109f1363e0b581d699f305840af866c99df19a4335816d06dd32be277863c99570d9c03e4ca386ce19aa64cc065003a0802632c04900960d3a606cc491786062c61647c398ca33bc0d58d228f1f006400d817a8f17256452e81bf11e51dce25d861a8e9f14dc33447358986186a32bc4bf0c29168e2c386010cae081c2d146918a0e19b2310c71f06020fc61a8866a865f162c2d4405f90ce19d401e8de70ce60cbc3c2805f10aa208440685eb0c8a3b5441383f1106609241d787350d2221b43108e528e6b0b843c2880d075e092401e8de710aa19142f58675079e3ba21f8ced5104e00f46f388550c8a17ac33a8e651dce21b41d286870f6a1f143b987c307e21d3c12b82e507461f543c5816f0e6a21223c5cee31dc90fc6732886d0fea37cc2fe885b0b160fc239ac5e10c7a116c26c854480bf0cbc3c288670cea00f46f38039006e00ec17b8855101a17ac1da81ef00be0f144198cab181a0b74124878b0f8a1cd41c1818b0fa91e2e38682670562185a02fc32f00be3994436405f85ee0cbc3c2867310ce20341da803d1bce21540f7878b104e017c1e6803b1b3e1d3e1f087f480bf01ac17b806d0ce60cbc01e8de710aa1e1440681ef0f160dbc41380690026017c01d806f02761e3c2c58b5716121d3c1958b528f1f0cbc339886705ee00f46f388550f0a20340f7878b002601ac02f813b00da0dbc41383b500d200ec03783f10e9e0f346cd8cf90656363a3c5c2570f0a3b6239bc7230e231e8c38843f18b520a7430b432f90ce19d401e8de7007200ec1f8858b0c721cdc3c58855103620cc42d88210bd6191476a8321063e209c1d2835107a20b8410386570d0e0cbc39387ba8f171cdc433803d1bce19cc323867510aa206c41985eb07561a1c3da87c50e6a0dcc1e783d91de11cde02f806d07e239842c58069006e00ec40d885b0e6e208476a8ee70776209c166880d040e2d9c55b826316a51cde1f8858b10b6206c02f806d1cc201ac01c803b05ee1cdc413836f040e2da457882fd16a51cde02f806d07e2398403486730e6e3b6c779886d10361f547778ee48e6f219c01e8de710aa19141f8858b10b6328c77b472983162c621f8c867007a379c01c805f002a00ec0368673193232bc3458e4510aa206c41988210b0a181412583d91daa086441383f10b52194c170885b040e36c46c885910b461e2c3c787b90f461cdc3948e53065e0e941a883229c8b32bc33a803d1bce215440d88210bd619143028ed51dce209c1d2865307be3912773c039007637a2657ccaf1df6017c0368015195e08642d48675007a379c01c803b10aa206c436885b104216142f586450d2218041728321074a0eec1c4880d0bc2091c22d87989b53346c64d818b17f932be76a88209933017c00a806d1dce08642d48c9900d60bdc036836f00be005410c80390076206c413885b07be081c77f8da9195e0bf46c84eff8d160fda64cc06b00d2326477ec57503a93266773867319323bee43683ef0d210dce12583729933017c03680151dce08642d482f710ce00f46f3806b002600ec3398855103621b4413885b0d22081c09d8c99101a0ed40f783cd1b1d32663fa8039006e00ec1288e1905060e2c3ea8efb109e06fc5fdcd1917f6062c64c4efb80be01bc2aa8557108a38744208131084233f277cc26d0bc13b9e01e8de710aa3b9c77bc06900da3bd616686169de70fa43484ef18d22) (ReplayFast.packedGroup 6 0x3e7603882d49f370f9c7ccc25707453dce22f847a8dcf39b43734f6f877e1a227b6c10d02793d861b28f509d73092c6e949bd87de3a3a109c2130a9626f253fc3bd13a928461de8688937b29fc53a855f14b2140c34d8a708eeb0bac31e45038a5619a2109ca7f14ea29cc7b0857104262814508877d1ece3a244f486930eea29c41d58f8d13a9084e7b085730ae229cc53f8a750d0215244778a2702e617c422f85430eee1df435987670de21efc3e48f1f13aa0b94109869314e1084e53a8eb90aca290426d82131f1a27a2109c86110be37cc28186050bfa175c23784a1137a29a42d5863d04260b4a75cc5531b3628cc1b28f6d13d1140e32883e1026206dc28180b51d713d865398a7f14ea1a5c52c4f5f885e169a541c1ef0c921652508cf5f0aa63dcc26d8a110a9205dc5414f5f8a923d847b74f5587560dca7a8c2e3063929fe7af8a0502ee3d547a8854f14fd3d467aa8f511ebe28140bb82e107a61df47448f879e460dfa7aacf511ebe281417083d314e63d544774f5f9ea20c947af4f519ea23e1c4f48a73140a05dc3d889bd07ae092c2a78a7f0efa3a247918dd29f2f0bb410d4f9587ae092c5f74f519f0e27a450281771ea215c42aa8549144e2a0c47785f10d660ec43df86871e3e18fc4ea8a711f1b0d943364f519d1e3e1c502817713d20f3c1f689bd04963d442ac8a4109b63dcc3be8e891f193d464de8a5914663dec7a84f93849a0a027c8c24d05593e3e12685e09f1b374c1d888ee9f1705dc1c14f8983de0c027c3c7b313d13e16270863c9f0714d43344a7f9506150c2ac8a7e892b118430384949efb0e3c31e4f5f93d23d7c2aa85571efa3e061e78e8e9efb15247be89e915061df43788e65137a290409881b7017a28ca7afcf5f07ba39944de4f7f8d4229c27afcf5f1efb05cc4774f5f9efa39947af4f7d8a8611842a084db1ef93d7e52c89bd0efa1bc47bd81b302623d7c7beca410ab228ca7bdc1bf11dd3d9e17083d31ecd3de673485e09eab0ec40ba8f549eef139c1d04f638c8e17cc7b14f75810e00b27b9cf610a813c7e3238f1e9ee3171c3ba4f6f94fe150a7b6c6031be53bee2f88efa9ed7056c09d4f6985ca0e827b3c77d0d663a243e48bef0b9a37ca7b2c1fb0b313d8e1da8686954b0b941ce4a9d8d2e1a845524a9995321a843498a9c9ec305dc0b988dc95332a9434b8a989507150c2a0845f09b62a0a53fc46108be29fa7afc3dd1ea13a1612483af1d093d7605e8607052534460cf81a31a213d6e36087b49ce339c40e2433385c20cca748ce910a853d660bb8f548927118405e860709253d5e170837e9eab171c1bf4f5382c205027a8c461017a150c0dac1b50de21df27a7c4670ab9087e11e821e9e9b01cc03b81ce9e97242448e86a112353d2603a84189e8f05a41ba4f4580e2135a7a1c17106fd3d06172831c9e7f0e2c0be4f3d82ba04ea79dc63d05b20dfa79cc1fb0b353cde12483809e6b0b9431e4f3384a238c2798c25b1e5f09741694f2d811637fa795c7bf0dd206622d6c1730b593ca60f081fc9e4f03b415643ff87fe10c2792c4530b4d3c8e1d286889e43153c20c84f902ca0c2e084830b02593c7e1db86869e3b114c334462f8d6618ba78dc08f01911e6622e87989e33057c09d4f1784860dba78ac6b90e160822789c4ff0ece1dda788c71d0d713c3e0b2812c9e1b095c1cd4f0b9df6150a784c3db0e7e1dd2783c2dd06fd3c1669284fd1a513c0e04780ce9e0304240964eff8d721c7415d4efb9c8e1a1a77bc1370d5f1b6c3574e7b811e39ea779c08f019516b60df85ac9db7105c6f347cf89561f3a765c0ed01993ad63af87789d4f142429e4ea589b614fe22f853e8f3319d412583b10f313a4e230853e9cf3043409d4e7382e6398e22f85429ca31ae438e82bc9c9f17ac3434e3b84960e12714c0eb0199388e1ff84348c43192431045478cf6151a704c6791c9d37d63408df49bef092477b4093808e024a6d8c5891b61378622f8df69bbf3194749417f8cf605fa2cbc5890b2d375632a8e789ba311247144bef8cf6377a3e7c5ff1ba11f1623e8eda8f7319dc6f047b38cfe3bca3d8c67f1cc51ebe3408eca8f5b064c5f743738cf60dca3d5c0411d4d1ea60258eb48f4b19dc75247a38cf239ca3d0c15f1c751e7e1e88e508f3b1164711479581e238221c0c67b0701164e2c28592823f00c408f45a18b0e16820f9c03303e507d601981f483e300cc0f8440f806a103a206c0350819104601a8410814b00bc05240a7805e029a09bc041026d04d602081348273010409c4133808204ca091c031024502fe01f80be818700fc06140c1807e0302105c04304150836021820c8413010c10441278062049a209c0350825083e021820e824b00c40924121806204823c4c67b1ba910960228424884f01142134423808a108a214c04508511b063e286c08f031f143c4474b8f421d2a384c7a10e111bfe3d086fe8ec71e843ca471b8f421c6a367c7a10d9d1d4e3d087628e8f1e843a947078f561c1a36fc7ab0dbd1b563d586d48de31d1c37846eb8e8e1baa377c7810ddd1ba63c086e88f371e8c3cd47718f5e1eb2390c7af0e411d163a287708ecb1d143b247978e8a1f3a3abc7450ead1dfe3bf87968e871dfc3a1471d8efe1c72385c77f0e151c063bf87008d5b1ecc35647498f66))) (q (q (ReplayFast.packedGroup 6 0x16242c585b50b7629820f5cf7b12a9070e83d907e8383127c7ed4181878241cc84382c103d617642c4858b04c219ac334818100f601940368223047a090c12090751c423c74804908b21024214841859110ae298c53088eb0382070c2db81d91b662d9a0c0c3c120e619a427a866b210e0b040f583bf074a33bc8478ea921223c2430b82790586424c1b48833002600440c0884902ea2c6457581911561424e3348639106a208c632881d079e0dcc39e86b30a56212c4238175211b136c2a04f09a0e6421c33583c119de07ac1608669211e3aa48488589211a163c10083bf074a17642c5900904fe0b543d890931e3a20d4438884b10ba1fdc32785fd1e11424e2c580110026217c419885b109206042d78175166d42463eb87d506d1423e67785890b1e080433486150a6e19ac2c48e212116420484290830b22423642c885506d1422e2c48b39169a422c5a45087878216242c7807500e601a42328db1040238848438b39169a2d24844908b96a216443068a62a1130b2c30d508780ea38841e08db103d6421c8424e218a9e3882843c1eb078216242c78073040236c484083bf0ade15b45dd84f515fe421c0c2817d1665421e2c488eb0b222ef2842c56f175d420e2b78bbca10315bc5b04db180d201cc07980f91b6141fe5a68569169d41f62c5858d0a1210d215cc28b05710b0683682c0a0f715b42b78bbaa0f3226c0525073a0e623c283bc48308aa1062839c1eb077e41ca83ac2c90c2d41ce503817d03a2255c0b881bf163141c61958b068d5300e4354506f96ca2c0c17e8b96a0db01a403581d6a0d716242c5891b9226246c2d78918890b1154079848509ad0afe3e38dd906fd07ae52d82bf03d541a65ab859117191aae355816900d2075a832c0f32011072635d81c89e233c4415a484d977a184c5c342bf909a0afc1df9064a0cf0644581506591d2253c0be817107b62ca278ec16d00fa090c83442c18d56363c33642bf87823c741609065057e419a160c68b077e0fd413c8f1d077e0f042ec8e5305821a2c2af42c18d160fcc1608d9a857f176433582bf20d3090413f50678cd633bc42982c0a0cb1a2c1df83f4a0c703cc2684f1d8d160efc1e0806700de01ec3358f1d1d521e84334853109ea158c2eb86370c72129c0be83f5022e031c72e42c18b12163c19d83670402418c160884f06d1418e2ec827f055600dc073836890a30904100484d877e2802355c4651bf90b7e16186168237046c16f830283d70efc50088e903d605d40b889768d53041c310c0891cb9119603980f501de36c20f5ca5f14b60f041d286831d1e0f3c4e881eb05ba118e3be8e8906fd07ae74783cf0b1221344288a5513a21aa416e87cd06fe37bc52485430a82118c23284df0c4207ac355506188c2150a82fc0f909a91af635e851ea0bb379c71e474b8e961db282dc23d043907f60ee81fca0b303c46ff4da3851e368a82bc1671c25415607880f90915414e07a8d8ea0a3136c2a2504f81f21852826c58b1f09412e24484f89df73bec7525049898e18526eac5871ba93a8e75180751b1d411e0af81409d571aec755504585d60e6a360c2db0d81410e787866ca08319fc81fc2e30c7940f6124837ca077077410c4f2f8c76408c79783a0a07305ac81bc0f703a938be1b28e2ea06b0d0c31e503380be01f2818c28f041140be17e81f09c4b38942f0502d8222043c31e502b810e039c6ff80ad1fb603242338f8ea05303a40e6502781fe048a812c4810bc1408e178825b0741408608f83570e621b6280fc7010e9940762cf820aa0371c0c1049019850e032280bc0db005e010407f86b70da640560c8812096e304040c2812080b7016c02b805316e2147a372c7570dc90ae635c871d0571404e03b853ca023116403d8079201f19a41ba500d81f2135a805c0710a79402624384d6a00f03cc26a4f9d80ee3e72802c13300160822751c16b0a7916de01985b70b5e3a8a801c0ef1b1d400622086ba88ff11fc2f042118096056c082807d042204ea7ffc22f006601040a587b69ffb054c07f84fd026d3fee3098a589ff31b543664ff7822618f27fac0ff02413f760f0820080b3016402a805b03e21c0436c86c71b13047c00380a49b0336247ee8d8086730ce431e4d899b1213cc6c34feb9fd617826c4c44d1b113fce24d851308613fc63318a5a9fdf02240564fed812a05ea7f5c09101953fa638086d89fcf0cac0ec820c9fcb1a4c34d8a5c9fc71a6c4a74fe18d4229ea7efca3514621a6c51c40c38102030a7eec43b1b06110c6c2849b088a361c284857d1d1e156a7edc08701ce032a7ecc63906953f5e11f82009fab09040ff4fd381ea37f27e8c4490ad6038c74d4fcf85a613e27e6c0d701aa35aa7e5c165062a0dda7e4c08501813f1e07180d918b932b60188035006632b27e2c227041d3f0e2248bbc9f8305941904ebf81d60a8475f80929f7f0cf40a04fbd8d721dfc2e14fbb867a057c1ba4e23889e388a7dcc1d903e109de13b81fe9f6f2c0c17f8b649f6b0eb44624fb39f660e9c1d488b69f67264c1d988d69f630a8407582cc9f5f0edc45b4fad86760a7410f4fab8d2e29ca3bac6810ee93e6e1758f9a9f531b4c36e4fa7811e05ea631c1ab18c53e9617583488427084c5264fa385d60fa41ce4fa1894214527cfcd290ad213f4693849b1a49) (ReplayFast.packedGroup 6 0x40ea1ffc44f07fd38fe2278e3e9c4f00ec713516384920f541be40979fee025c0c1516187d241128a3c2e9228d457e0c88cba9f270b0c7c9515d82ea150a80fc3c10d11134e269868e8ef7090c3bd4763867638da209c0f3016507ce2238591015a37fc23982610826407c0f945c3888a18342b485c31d5e1d8c3b6515b89fa040c09b51599bce07fa0f9c22b0b2207640f94ef381da127c779515782b21994292515581e244ca8a9c0eb1e35454617e8126a29f03cc2438feea073160c81c514d854a17828a5c1a11791452607c82d6812b025c04a85e0a28f0b9c0165145893e03b4268474b8be2117c23b440d8e96103279ac6811e69450e17382e91cd1450614d913f81d6024a89ec45d08ed3d6e78f82db1eb544ee2288432a21f3f24081910ea01701d480542938bf60a4a54dc699153544e61d788d8a26f0bac786513587520dfa899c0891bfd44c6054825301313fd60a38ff4a25f144c09e512d82be0cf409d45238f6e1db4291512b819605042a981d4a25309841015127865e10d2892c0812249445e1479116a24b034c0535123801a07ca890c47f0159447e229807ca1d702148754e71830e00bc07181491ce13bf60b18efc9fe711447f9511d8cbe149288dc57503a1428607990a0a233127c07680caa22f167c1075115830a067c0e34ff7822a3fda7e7c0210036004c0138fcea22704dc888c6e5084d443e6f28132a1bf05ac86f474b8e96147a886c18b2205442e6f38200a213183425c5107891202b2882c0ef1bfd440e04180a6a2031cc437150ff9d1e157a87ec08101a6030287dc6f5039543e604380e70159202619a863c900f2024403807ca003011480050f78026006c03e50f58022006403e4309861218f26c4c89b1b1139c6020819f1ce143ce81690d896e3053c5b850f1862a383a877c08b011a1782871c50b21c543b601881cb0dea1bdc36986bb000a04820fec23903f943ae24780c0a1d306ac14580be9f9306ac7e450e7a05a04f2859c031216543961fe859f0849438e0b08f6ca1c3039c6ff50df806e03bc03e429b8536178286ec4fd0269436e08082fd023d43660b0850b0279435e385820c82231444088813ca1ab128c76c50d3844a07640fa50d1894a3bca867c4e10a5613e2001c7470f6e000c21141c981c207225e4c085017d1eb63d68bc903122f4a0c0c1810d1142b6856819503122ac2866c27d050603c405650cb89fa2c5a70fce1f0f520d2410e50c994aa16bc52b50c7811e3972862cb350ad62cca85ec5d92179430e1b28850a18301240258fd8a17f28041ea89e695ef2bdc5ab8b8905fe2bd2572c0d515c942f614190a5050142ee0a380ff026542e62da8a60a16f16bc547509fa1362ecc2218bbc9d9b427c7668b649f730bfc7dc50b582ae053c58050b38f6e1b5c09050b181ce42be04380c8a15b2c940c38abea1572e240ca8abca153036c853c083014942962c4858f1fad428e0b181d695ef428c57b82f915dd428e17d82fd16b1428624380ac9f830dc47e08374a13f08c41158b52a13b00d40198b5ca137112c2238bae9d4307647505099a132064c0c48aeaa1332bdc0c28b249217036c0718ac8920b24144854d898da6362284bc031006a2bea84ac2a105a941f683e8abf03222bda83ec19320f9424e00c80610159424618b8850a11f06fc4ab5087977a15ac5df507d832a2ab215cc61105712d9e5b38b87044e2dea5b3c23504562d9a443c8870d7541d6229907ca0db2c042b58afea0d72d240c28b2ca0132d340c28b329d6701cc03883769c9701e403d83768b6f16242db4e1382ba0732232c06908c92a5e09a8eb30a3d2a562d78a6a8b6f41ac2db85bb11d5243e2da85bb121d241e70980630d511b0e0c386c28d57056c35546c381b6020c0cf80a50d86071a355c10502590b062b8866c8303152c1e082c120121aac0c0890716a12a4e21e86b6920f16242c7906d08ca075c03b8163040241bc4e84181858206042c4858b14ae16c452a46aba0120b040c083c10b12162c355885116722d444838a930b76164454b8b490c2a11547104907a0120f04355818116a20b0432d8589152a197c83a8e4b169d21462c4858f10a124162c4858b120e16c44824a958b6216d454a50098582060432d83c10b12162c4748a5514ae16c48478acd04f2185c52c884d1b62402403c807b08b2421a847c191030e2c0c59b84f51c1e245a83fcb91171a11d455e5073804202b2834cb23163a0bf45754f7b893a10ca78ec5911691215e0a481348583215c83f84591ef60f046d881810cb613d4279854f09ae185c13c827505923c7472582c09e3b17642c48b4916a22ce4330859110b2215478e8b3e85830b04581906f0d4a27544628617032209e456642c18582185c13c86610b1241a457a90731579422e0228041162141fe0c0865b078241fc03c807b210f0ddc48b507f8782215c6d8818120fe153c83a84d6a0ff388432d8637122e3f2c27c5073832223aa7bdc3c110ae36c40c086ab1b1e245a784c6370b16163428a8db3893610ca48bcdb30cbe19845ca485783020f0442b86ab20da11946c78615122e36ce5cb8663177d245e2c589170d4a29a248bc5890b6216d45314857830216242c58615122e2d443528856922f420c160c2c10b12162c42bca690b62298a2dbc5890b16245c2d889108583)) (q (ReplayFast.packedGroup 6 0x28b41db85f10d0e1ef43ad87bb0ee20b6c390830306020474529874b02360984304867510de21ac3338b9304623d6c76486b71ca2137451c8db5058609e44e18c1f235a02740ed86ac8e9718fc7b286670896111c3a54f65888a11243a5478993b60b6c8f583250cb60dc431f86eb14161e643c489a91eca15245164f6584a20edc5c4868108e617c434387bb0e420c040f490cd21de0a0a3ccc6a114bd1e262f983b705b63d8c3de87bb0eb61c8418081e903de15245338a2d14a6166c05184091ee51bae32d832506f20afc3758a7b0c7e47b452f879906e247ac4ed83c723e623d41d882e10a9228b452985f102ea1a1c69f87bb0f6a1c846f783010f1207a4122917c8f330afc3758a7b0d3e29d48f68a5f0c7e23d48f98f651d92299c51c85852092185c51682c30f32270a8f9c9a91d0a256a8f6c2bf1fc21bae15f88f505c21a0c2a58a5f0f4e153c8f98a2d14a605d42e4809b014626a480f91eb13b6190c37587770efa1c8474483011dba1e240f489c3048a0b0c13f46eb857e153c51688f523da294a2e4c45f02ea17243ac8e6d0a85172622f81750a861df43758e8903321e242b785c923f148160ba90609d5b3ab485451e1849a0b0c8f082809bc7378c30b4e359c6a049a901c0ff2165480622f879aa3ff0eac4ed4e6f8d0239ba8fec67d207d103e223840ea1d3035c87451fb8ca2180a541c5ef15053d6e3238f5aa3f3117c23c47878bde2a0c0f78786a3ef053c85951f58d3e29d28f9c3a9075a276c53d901f135147c61e8892aa3d70d4c4ed51b988b213423d3c6a514e917463bb877d0f4e3a242e883829d0b17cc742513580da00ec01c806b06ea0c8a7abc07109a13d0e17083d31e8526b64ea89ad056626325f7c3d317dd3b761708edc952f053454b4e9182ea44d23cfc67d23710afe15f869314a21a6c52e83d50c9a47cc3cf8e8923ea1f2c522855323e11e7e15f869323e623cc34c8a7322c61e7c4d382df13810afe3448e911fca1a4c74883a507aa3d5c15f86931d22193452883d511e605d48f591f59d121f2c39e86b309b61a3c2e585449eaf3d5c8f9ca5102ea23ca15fc6931d22193417083a5146e0afc47951f18c0628da8f7c5df05553a4634d83a507aa0b842a58a490a9e288c22f88e902ea3a441bf51ed82ea398a8f5c55314890afe15f8958a3d3173434746038c061a3a8f3c0e50d6d479660d8d71030e34fa8f1c24d0555478687c82aa892b02f424a51df9fca297a8eec17512ed2fbe170867917dd476e741837c9d0b0ebc7428e839d061a1a54fc72106012a6e54c8a9b153d458e1d69162a3b312ec30a4df1a05a050a54cc65b0d3e2a625f7c177232a15142e7c5d30b9e37c45f7519587a60b840bb919c8e1f0eb412485e92329178e2f182b315061c3c72251d78d32297a15fc60302e20f6c15f868ea3ab02540bc51d39bde1e0a8d1c1770cf63e548ce91a2a35b11848d64eb987ae3ae28e8c63d234b0bb48d251cf882645ec30d430d861a18f28e6c185198d472e01d80390641459e0ad9166a39308ec16651c78cfe39ba8e2c3910bc1470e25d8467091547060b88d1ea32f02548cb51bf832e2f9a8dec25122c146ee1f58f0c8d83193436051b983023e3a8dbc03d0076166a8dac061005946ce30c8de39bc616628d8d0ef016146568ca8382920705dc0b88902a35f0e8c1cf82e50799103e2c8840e8f3317c43038798a35b181c3cd51ab809601342d551a98bbe09fa384c2090e121b820eec1dd0435469e03890729dbf00a40158edea27b12b489e45938bde164a8d2c2ef0059468e39c85450b9e1e9a8d0cdcf22f1467e0ba897ea33b19ec3bb877d0f4e3a242e88384a33700ec01b8284a33300a40c151979fee060a8cac62b0f3509a605185f504d1464e03b80710599464612182cca31f0434896518d880211c28c5c32b1ab146260c68d1ca30f094417283bb07413cce1dd8f32a30b0fac12b839e9f330fac7cc518388be15128c0d0ef015945fe0c9819517a145f68668089050545ee07880b2a2f3090c1ba513787ce44da8bbcd63182a061c69a51759caa1512899c0f3226545ce07a81cca2e33fdc0bd516f850243e47c8516d86ea0c7a2eac45f0baa1e6c74487791bc145ae3598542a2d302240585167820a04f27f7c2e102ee136c6f88f568b2b17ac266c6450b29131e12882810c32131c2668feea047009c81145a38b62168a7ebc2eb07413c2e1418fd70501009e011802702f5376e22f8f0a8997132c6ed503d85ba0e9c81e45c38cbe170a876c14f21d93dde2c58f788bb71a047bb40978bb6025a206c4450819459683a863c80070114001502182a240827e8c1571fa1139e34084e6880b01342024e0988be3822887c1ab221d445e1159116a1d3021487451158292445280bc149202d084601c8210a2c70b848b1515b829a456a8abc44d22ad45460a89150a1b7054486d50eb81b243aa872c44721c943760a690dc9f7308947dc46c382921b0a80ac14f20294076115901ca05f08bc8174fab8d3a3eaa7dac3a71f693ebe1da8fae953b1a8c54e4dd181ca3742765c49f1d9544c623591309f9f04a47e750a9830e42a26eac5ff1ba9030e06980c284ef08fc13b4fcd81b23f327e3c0e51f8d3efe0af8fbe8f57051c3d547a984761ea23cfc67b0f3d1e561218794a1c3021c870503b8472) (ReplayFast.packedGroup 6 0x429430b478383d200ec8608aa303b618e42c4858f154e0c748f091c9047e056c08281ff1d3239741618e61068e47e41fa85db011e3dcc53d8a6702de16543c18e6d14a6418451c4aa7a18e4782551caa70cd62a8a903c5d904fa276c76789a89d3316242c7803b047e3a640ff44358b1616342868434a3f3472431c90a5218e459c18e4b5396a616445b94aa38b122a8c2c591eca3eb18e416182c904f239848d68346a3e7116430a51e18c2e076a553c1db154e185a767c3b51d9d2a9e8f0858b23da47842c48aa38b162a9c55151ed94de16c453c51eb8a9210628f0c1db10e2017c75481daa3bf06fc47a4ea98c2a3aa407c8368a39318e42c5858f06921ea47ec4f1d9e3a2ce232ac655033946b62ec827f05860fd28cec5d904fe0b0c1648e608e6f098c56641dba33a076c53a91ad06ca152c39b51ad83b629d48c181810e6e3e0c8ce518393b621448c1858914ce46b44d451b393b646b60f78b64a33b076c53a858914ce297c8c18e910d460d948618a7b13b62d940c081ef1351447e3518a7a83b729d488f866b1d22076a8c1c5890b16299c2d78a6ea2db270c15989a8a23f19ac54e51158c720a8414f8346a19b04147724e918d4a3a42863c5890b1e09d4833c23f03fd41368338acc8e6f29e434f8a7a88cb1194706430185ba192412481ef1c8a1cdc1804ead96922b1459680db029e3ab2802c48d01993f9648b8a709fc306a40d18ae9166e3e5608690c69f172ba45d5828d170d3dce2eb8079097e04f421584a69ecb116426a4aa99eca297a2f1c2470bc52a9e53785b114cd2a7653d8a750d3e29e2326c6930c992a665548a9d15322a9c54d4a9d953a296a554caa914b61a745384aa98d362a6a553c6a5154d2a7654e8aa89ed73d948ef8a5a9ecb3d9453b869714f13d967f28fe09ec7117c2308a1e9ebf03d48c84e9788b23a5a7aec9b90566266a7adca590d2a297279bc69510bd3cae27087749dbb0c541b74e75809a011c2338e749daf125c30a4eb1940a282434f8a069d4304147b54e9b809a447a748c69d14f138ce1198e329d1b0b747484e5f875a3cda2d2ceb10b490a4630082909cb317cc1dc868686670f4c1994c218322308271dc7b51cda460a71bc4510869169632a85a49bf3193c3474dd384963d7476b8dd28c470ebc2f982490e7a1efc0ba86870c460e0a35fc5ed0c8a1a1a22ec5850bda117435f429187a23b741038ed70521096e178825b074537b687780aa983b30740c38d729bb33cac7b145ff98f235e40d28d0c8b4b17fc2d24dd78be23c7a6dac0890059307e0f78dd6979300ec01c831e813b02744f74b9380da00ec01c806b22d92a7e2dd85b114d1291e0df88e688f3010c23c47bd8aaa291236fc67b0dbd1eee0bb8f8b0f4b18b42a0479989b605dc2a247898f12151236fc17708c21b7c39d87791f2a18b42a246ed82ee11846fc86ed1cbe37642a2862d1c751e263be86f1036d1e1e0b883828f0309bc82c477194161d2e1d888f48e4b09944d447238c2a185c07c84d08e3f03ac14f91c88de70f641ef89dc8dd31a4c4ac462f840a18ba133c26b01ba099a36fc24b23591b068ce85448ccf194c347464d8d2a29c2320c6a314b518be1588e5889a7134c3d245a388a610d22cbc6170cd2165c30a85939d1a19aa26ec08f0305131e2a99166895f17d40518e08852f0f0c34441e38476078c14b821888f30894750440b8dbe1c1c8024355810202fa0fec27503f90cc6816813a860709e48aa41f7834a035488a86f31791046e07882d6813b294c04e8a7b0dd6282c08d8a1113b507b604a817a8237027453d854f013a29ec08d81db8a96297a0cdc02100e204b208dc09d14f61bac505819b145a190c1a982db11ea0ecc08d81e906021c9437485ad12b5046e08d859914cd046e33c88f5013a29ec3758a0b0b0a190408d91eb13b60b6c2a58a5f1ede26a41d981ef03320c042d887230e3e29bc3ad86c109b6291c7af8a391bda153c516419d8cf23a9426d862e83373dbc4d4419987661e1a08dc09d14f61bac5088a0a813b027447a40a19ec60ed40f78a9f0f7502768fa863f0dd6282c3408325013a0b943cc811b145a0284537819913520ee48268a471df6294a0ccc58b0d020eec799918704a238648be809503ee131c71b85ab1d92100c23840a1823602743758a0b064a167405089a90776461c128917d03d207ec6fd8a6723c216c42ca89c30f061e042d140a1823628b42f887990ace1bac50586090c7e21bc43583b901461a1c3de87bb0f7e3b0c3ad87111d0e1dc4374819b1472130405089c303b6299c2d8859503da164c2058a5308be11e40ce8e9b01c60c0c0cc419d8c9a0d54333815702a606720edc0a30b1239bc22d81db08f5066e08d8a2d0c7e17c41dc86870f7a1d6c051845d08f610243df86e91d0e1e640ed8a670b623754523852709c213e408c819b14a60c0e0b9895a83b710246f3411d89b63a4a08dc5490f31028612385a32366299a04ec79913b60edc31f8549145a17c434387bd0eb6294c22f811b148e02740508479095e154c51c411b8c7e3bea04ec64d23d618fc4ed8549145a0edc2f886870f7a1d6c3dd877105b61c841818301023a294c3a5811b0e4e159c437886b148e149c04e86bd044a0cc454b81731bb5027632691eb0c7e0c9432d837113b61e2434183cd0a92)))) (q (q (ReplayFast.packedGroup 6 0x8245cc870b0b72035406d80e115c22b145c085bd810e02aa2dcc5890b161ae45d985b90b7a27ca827c32b0452010c31c86310b161cac39786db0e06413c1078001001604dc09984fb034a067c5708b2d1de62ebc07187b7087241a2383c32b0452010c2c4858f06ae0d7417b90a504062e041308bb301c20ad438c8707209e083c00085b90d7541ce848885115f60bdc0c8814f023d41c68638363173209840ca80a4a0d3107c833c4051759413e114832b0411412613182b4851f162c2c78287051e08845b94adb81aa038456d500f94ca1a6c52a4fe18b6216bc5384fc39f86067c0d08ad09fa3162c2c7823b043921be4378b3e9f872c1c0d58ad49f6f00e42c7858d011e041c01649039206467c45a4f8b82d615fa588c1911569076e31c85890b1e2f2418d831d04ee433204ec1db1cb202743354a7996162c5c2cf8b1090df41c459d472597122cfc0c990ab0d522bd222bc56d176102760ed85890b1a027439284571f062a748248a7910de01e420c4e21a2da29d2392c72508af0274710809d03b601e403d8457201d3dce5548bb494df29bc5a5486f8cd221ba7a3cf47089a112c5dd4f479f862efa76ec5890b1a41da554cbbd0b3e2dda537cb3b0b3e2d42392caa90e6e1c943344899888e11345d847e982ca3b723f3c58b0b1e416a04ec7e90fce02740ed85890b16163c30a86172022090c07c90c7043a3d1c0b6889916a629bc2cf8ea910da3a6a7a3c1db0cd23962775c43317593aa65d6859116bd1fa6754809d23e61fa253cc16d0a6a21be8bc86168fd305b404e81db0b1e163430a86170d12090c07c917921ee43d402f887100591f9e04e81db0c6e185430b80f92022090c7238eeb03021a2418a8a7916062d4427c824302da21bc56681910fd21f9c3bd4eeb813a3aa4392c8710e493aa604e86170486076c31b866906ea059427c47258c2e090c0ed8615202203e40b6877b00be1c92723ccef06e129e66fe8f470b0619a204ec5890b1e027412081ff03022a747c1873794ea447c52f47298486452204ec7371c8e090c0ed85890b1602745338a6f14ea29e42d7866919de2e840b683150f2a2c0c56685350b1629bc2c48a670b5e38e439488f48e6f076c2c4858b14ce29bc53a85af16ca21345c390111d52297c3518a7b030226a483287369d53076c04e8a790aee19a274ccf1d16a1391e0ed85d90c720e94723832106e233bc121827d230629d2723c3a50d12391c121823d1d32176415583a50bb218e43a583a1020e3e9a74cc3a50d12076c2ec86390e960fdc1cd4e59813a29e2723c3a503b618e47758fc08e97282c3a58a7a96433c3c2a49072963b057c87b912c9547282c1e8c3d113dd08465bc856d1675076e0ed821110e221b430b8ea90cd52a0e54191d3207921be0788741a1ea37fa260c4c108cb06440c38aea86c716242c79066842347840ed904f0b16162453391ed042206044d4886d10e2076c31c83630d121854863845916ca1dec27a81ef063e276a1b1c58b0b12299c8f68a79042206044d4886d10e2076c31b86890c2a245c86382431f962d940f789db06c601f418bc45509f1084618b82111546162453389a908ca21448d9446590e208443a081da862f08440ed88710e82076c10888f515460c5c581885113b611947db8b51174206440c28acd166e21bc8a786188e830d941b083630e4b1d0430a431784220c5c551831510a22d942c48a6713b607bc4d490f1166e256c23286ab16a2067c58b43179546176431c8ba1062e1c9448383a114f61dc68ff8a0a8e4b2a8c108885116ca2e842ec8724862f2a8c5d082110bb20c5c53d8b650ee21c9656682830e491dc643885d90c721aa41d0877090df03c413c8303078a3e6c8c84783957e2e6423a8b9c8e8321b42658aa88e5306445a8462195662cf41318b38868f163c2c6806923690a9e0ff8313050108464ad87411fb218e41a488f50f06188418f8e9904220d1c8608aa303b61ca41e48a0b07ea46b40b882a70d5221ae5828ad3034a2c623a0c8f50f0618e4310831f1d32084486085d912b61d0459c8b3d1c8e2c64354827f1566098c4d4474191ea391c47a81bf14be1e0c31c8621063e459c29381bb037a21b486082f710d621bc74c8211068e2a8c19285d91cb209fc4d483c9163a0e2c3a04b1d963a2c841318ab09cb3459c27d858d0d522c845918b3504661af421f8449165e3fcc599462190da1e0c74c8211068e430455185d913b60f1c1e6827f12b61ca43558e5920d204343104e5991ea391e0b98a528e5318e41a4838b16a22c5c0cf8b36868f18e42c4831b14ce481c53d42118f064724108863906361aac57b89da842347243c18aa304220d1c1dd86ab20de276a260c72915d90d1e0ed82110f0647d2108c3c923923a643c190c11546076c31c8211079a0c7c260838b068e28e611d8e608983176431c83a3020a13d427b909d098245ec24386148983162c2c787a91b1a18247728fb11c52088c24691c316a22dec5df855100863f442608bbc84233e6c8e4810d02de076c88a8dab058e1e0c31c83cd063e08447b98a7b0b12299c51c8a53135223d432284610a86391c72c4e99a3c247245c5c15d22e51d061308b97170e2d945a88bab02aa38441318fe10e562b343a090e11f160f9257cc40909f12a9e5ad8b8b05fa2be23c1c1db0f06) (q (ReplayFast.packedGroup 6 0x34436e875108b211445d88bad1766437427e859f016e10a48028ae081972dcc0628b0f028e45b40188043027e1adc068820f0232032c5628375051e2eba1bac6390b12163c07280d901c62e045708b49048609dc2de81691c050a3e0658ac5018a04fc5878b730e0a1d44104845908a22ec45d68bb309fa40742cf800d084d08265b980c5161e051c8b6803100861b7409f86b701fe18e4318858b04122ec47848405175a3ff486e832d174a42bc5c080e1213908265b980c5161e051c8b6803100861b7409f86b70f2618e4318858b02da2ecc10484fb080a2eb42bb859f0a7a196c2e0860920c908260b680ff028e1eac09b832d174a42bc5c080e11da22d2209fc58b0b1a10e484f8bb3088236cc5d640cb96e60314587814722da010c01886390c62162c09f80cb00f205b40b48bb11692036c35b909f087e3c24833413f8d96034435b909f01da03dc5708b49034a0d52065cb73018a2c3c0a3916d01fe010c01880cb170204fc57080dd0d6e10e436e86390c62162c84b813509f610145d6843d083e10745d7849f12d504fe06e86cb212e0d52065c0c5161e1b2c0658ae101a6426c1aa40cb841e04fc0658ba4827f2dcc0628b0f028e45b402187050dba00c41968209217607640d68b5d165a00ec4178ef30b661ada065c24305420dbc7d883ef1e36461a062c20f0d96057c1478ba5027e03145c080cb06ea2b1438b8ae105420324010813a86eb1b2c1478ba5027e03145c083750872057c5b980430e0a00c42c4858f04ee2d740ec822504162ecc2cf8bad08a611445d88baf02a610dc35b47178d960a3c5d2813f018a2e041ba843902be083c8bc8b73008600c406981410a622ec40a9901086eb032c1218b1c8197162c2c6807501d603e40788ae1175e2b14061848d091e3baa062c15f041e2dcc02180310bb2162c2c682b1044e0dd4155813b0042032c38b8075018a03a4076843316922ebc5d6814f15251c5e107815f0bb20ac41ba82ab027600840658b73044e010c01887171692053c866471782be083c2ec82b106ea0aac09d80212255032e06880e50196127c5d7437586ea034406e80d70e562b121bacb7302be083c0188bb321562e2c0a98bb10a16050209fc15f041e2dcc0218031050e04fc5c0822705162b8409d80210192034407480ed1692053c84f86b6851f057c1078b73079e0dd4147828915c22e040758e8f013a090c14383cf23220dbc79986f286eb2dcc38b813f1702089c1ba8baf0577039430982ba86eb2dcc0af820f176642ac38287510b1a3fcc5d6859f203a003421384fb028104fe121815f041e2dcc021879300620dd409f8baf086e3f145d88153089240468b686b69f8b2ebc32d9075175a2ecc84f859f045618342e0413f82be090c1ba901101f219a487b850b027d10de07180df16923804562420f96e63f1419e8ba5064a1c1431b86390c6210dc02b814f02a62d245d8916521b22eb40108bb3222e167c570820f01d2406221bc33d174a0c9438280310b12163c8a4916d176642ac5c5903103b22d7401d8851048207fc1898f33173210dc57080d701a645ca21bc0490b1616347ca8b2d06f6280c2cf8bad094a144c21b5031a06208341048ae10b3e0a1c06684a5175945ce5628277170145268a4916d84562eca8a4c0d10086433688f86b69f8b0c945b980430e0a1b7401886390c62162c587834f028e03fc85d813709f642bc5c0822721a2425c03a80d1219a101435b8ae1175a0a2c20f8fc4a12f425c8a48ae1034a2d22868c14701fe04dc27d86390c62162c03c816d080a2ec47fe8baca19b18e4318858b00ea03440768405219a1ada84bd149169203840cf86b7165a3bcc5d790d1212d45260ea85790af62ec45d7844923cd42be84d8ae101d60a8478d8b2d033e42767068b48a1370694834cb491fb305a48b94fad8486162c2c7821d1f5a398419f829f064a2e945878ae1036242ea5c5c04304561ada4e5c04300822dcc19f8b0e905f09045d985b99132426c22080f91d362eb22bfcafb064a3f445b986390b160d440009077040e2d7418f82fd119103d607a857f0656384c587457f8b7203d4102857f039a2d741a8863902d6058c0ae866f15f60c7c7ec82fd13951cae8578ae08aff03d411483510b12163c01d823f04ee429483b8ac505ee058c1ad872f0afe00bc114835100862ecc2cf882f175a01f421c84510f6e16ce06f8bae8aff0d44335858b14d500065c580011692058c8b94001a0d215fc2dc85b30452010c2c4858f06ba1cac3978703041200040ec87b716ba036c13b8ac48aff05140aa8159169215fc5d84f1580862d7484e81d91e2941a65c5832506563a8458745b386a208142c4858b0b72447c5878fd906562ecc33589f50b6627da5c5c35120ee41a41958b0f1716447e8558bb2a19b2ebc84bc43d17592e2e1a8907720d20c9c5d28b8b1692433457d8b5d05fa054484b822900861edc39790f18b720d7a866c0d501b62b8456282a1010e034406450c18b622eca855c4391132110421ac43517592e2e1a8907720d20cac5c58b0ea0ef18e4863831d214941a657d815104522d740ec82fd04121c0c3958356a09f16e41ad482f8b160134860882f175a167c5d94707810e41622dcc661176504be8278351040a04bc7ec832b0452010c1ab835d0e0e2d7484e81d905f2) (ReplayFast.packedGroup 6 0x1cc41af865b0da61bd483b8b810dae00c407081cb0f6e159c21c851d17620584060c50b0a7902de2438412810300045968101011e2e340a88081023e1b64398805921e1020e04180dd014902060008b2d011e2e3402c8151023200c431b86390c6216242c5858f0b1a0bf417d8b5d173200ec83b82011932080c71e827b170201ec5d9826116e62b1406e8043214e1b1435d900121562eb47bd8ee6800300045a4857b03a1000600080d5027d00060478b8d00b205442c4858f00020bdc17e82fb16ba2e6401d82011932080c71e827b00e609845b98ac5016e029403f80811cba2b840868f1b161e0a1c09740b78d8a1b1c38e80c480b308dc5d94001811e2e340a880c1038a02dc5d281cb0b16163c07b86c50e32048402c87a916e60004143915315c2069458790e308ad016604781190c720c7c5ae8b8d02a22e04104805922662b1202cc03104c602946c4880b0012016435b42098bb2453c13f4121811e04642c4858f20ee2e0409082031c7a09846d88b73056a0a1c1458f1b15c10486047811920ee2e340a880310c720c74090835720421cbc00280ff0f6e05a688f8b0e82430e2c01d85d90b160c946fd8b7306562c3c0248f9502170aac1f740f7811e2e340a886d5024d03060478b8d02a2046437b86f90e5a1c6c0608b5d20ee2e0411980c505ee43c2062c08f171a046483b8b810466054401885890b16163c2c682031c7a08045d9826116e601ec80082b5175a0a2c219849d15c1030637a86d322a102de0d4813e811f023c5c080f71692038409080c5018202dc369889b0bb2453c562810b014a001c839827f116d03de06080f706e9023e04790690243031406081910241023e06080c5011e04868a78ac4811f030407c909d02d202dc44d808f15c202040528261018203e4121836316ba0b341438bb30462048420f86d3006217640a7811f01fe2c3c85586bb0f6e1b3437083551f5a0a3c157408f82d204845d980c5016e1b4c023820f011e2d741188fd91692053c6c4811f04c203f407f8e5d161e01ac6c690ab02761c7c14383251e2a2dca0b4c0c1018a034c09f4121818203e409080db2139048606080c5016e226c09080a5010204fe7798ae0824b0a8478d412185ee21445ae80c1176608c420f803104c207bc3948609024205140b68bb11132197c7de412185ee21445ae80c101f2090c13087290c1207bc5d98231083e00c42c48e770cb619a47688b49029e3ef43ee85b8818b048405b8b2d018a2b140c581010da60492090c0b711362cb40628ac5031604fc0908b80827f037408590a6824304845a482f7018205a473b81690cd2160c71c4121965a0314562818b0202030405b86d31136053c85482bb023e09840858b9905ee2e0412180f9024103165968101083e02dc369841d169241ac0a7811f05ee21445ae813f0412031220fc04313961f9c5b9441d818203cc1bac5811bf90aee08080b70da6063408f82f705fe21445ae40c5818203cc5968101016e1b4c5a4906b029e047c17b885116ba0bfc5cc80c51702090c13c8121859a391c7cd83c2818b2d240a78b2d0062038435d86cd018a2b848a5828b051a2dcc5d2833b0fcd03160e080c1816e1bf401880c516e6010c06580c11702089c88d8b49029e0484143828b15c242c415d911b018a2dcc0608b81044e010c84f8031158a042c75642bb81822e040628b730062010c05b86fd0196089c88d8b49029e2ebc84f812105162b8414386130d761d84781848d210a12da090cbaf0c26427c77f410b8b12163c13082631faa2d72060d06902162b840908ac5010202dc37e80c516e6032c021909f175e226c018814f20e206445ae9125044a1aec37b86cd018206a41478ba48183030425581c6851f42bc0d08b0f231e2cb2090c10b15c2090c05b86fd018a2dcc0658043213e00c42c4858f04ee03c45ae8225024209e418182cd165a0a1c0428e0d1692053c0d086bb0d9a02fa090c58f0b1209dc5ae810b048603145b980b70dfa1b4c08c85d90c722e6419082ff1f72098482c8089165a04040c6811f029e051c5a48b0f1ebe1e84157410b816e1bf40628b7301961b4c023820f16ba3f645a4814f021600dc0438e5d01fa16f45cc82ff0326047a085c031018a2dcc05b86fd0196083c5ae8225213e010c7ec8b49029e1aec37b86d311362b140c8810b04c20294003812082172d7411280eb04860b347d88287174a3c54747809d07c2042a107c047048602dc44d85890b1e00ec42881ff04ee0c4c17b8261158a2e640cb8d89214e051c5968f95161d032e5d785890b1e039406c80df17022b8456285bd04ee1c1c5cc8b5d04c23ee2062d09f175e08f473080c501ca03645c0829f15c1031606287e7067e2c3c0a3823d1cc20a1c4e580310d761edc38c86e11f5a0aec5c040c5847a398414387e706762e9419f8b0f0b12163c06586e10d9e03145c0829f15c206c41aa8ac504ee2d74104c2311765032e7d68b81018b08d45d940b78bb21b7405b87e7047a0cfc19d8fad064a39845878ba52176434415681a720522d2205bc11900622dcc021820f018a2c3c0a3916d027e1adc05b8baf01be0dd456240b781960a1c5b980c5161e051c8b68031008604fc35b80d101fe083c05b8209158a037406d80d317022d24570824302d23d7c023917905aa060481940b7850e))) (q (q (ReplayFast.packedGroup 6 0x49e1008235046e08c45be812716ad08065cb8233045e2e1c5b2812789ee41da052c0a502d2036c0008edd1e8e049c10084f721da2c0a100c1690002064427b8b02824f05a40008201024e064427b8af4824f000476e8201014a05a406d802f0cde12dc7a38127171e01147554201814a05a433784b700023b747a38201057213dc58042b982d2036c01780010b1216343328a5b06ae13dc74f804515f908060b4866f00023b740c882b8824f16242c6844f0832152448240a582d212dc0008edd1e8e162c843800520da08045ca8237014a2edc7118513202e2c52052c23702d2064406d802f0b12163c02290010d6e1b143699015024e454400382f716c644a4052420182d2000476e9087000a41b40c8856701b600bc25b8f47007a15ac5c88665046e080437c8bb5008a1adc02e86d30e8a175c7fa8521162613ec0248f95094e157237cc1690002162c7118513202e2c4a100c1690322000476e80db0136162c86286f9176a38fc25282008df3040402290b28db3227c7f08894847b08d4116823316ca42445cb421d8bb2162c2c7823d0436087470a833b01f23c9a36acab521222af2365c7b70eda4472363c4fb09fa459c5894121809204822dcc449096a3a7428f45b3834243aa2c1c0e101b62aea2bfc15702922c522bdc04500862dd225bc15708af05545ca444184463984766443981c62b9221bc03100662bba21acbbf21962ee220fc5890b162a3454785bb150d0e6e59a8b370cca2c8a073cb451672031459d81d901fa021c0738aed0c6e176431c8b07022e0d3c196830320362d04190839b0da21bec17f8fb9023e0eb44e241698002446c76e8168883b183c3308a7086eb1834426435b8ad2296a1abc44f23d50bee0b18ee08577197c53842b98c2a16da15ac14724050a3e19f87e6841f0ebc343420980c6073a100c03d0c6e18e42c5804d1c463b9427b8513022d07d627e8a9683e3058c70041cb8b12163404484891e92441a097c049021a04ba0b4c4f316a22d3c0b48b4c800b13dc000c005000215cc5d7400180022bec27a84a917622ecc0b4c6690c2a197c3068a7082bb18dc024804d0a2904fe0238f74824709fc1e6408f88b214f2002c00115f6023c07b8b49000a13d45d8856d0245023e0028baf011e2ec42b481238cd2296a002cbb300022bec32f80048243041472e411982c638e207bc163206d03d627a866881973eac7ad408f800213d457d4083808e3eda040c58b0b1a38da02cc16301de075a002c4f5176100060028001223641ac0658ac51692453c0408b8101c2023c5c6808302a203d45d890e3161e03fc02c812281eb03d40028001223641ac0658ac51692453c5d78081170215ac30d8ffa81eb0014000911b20d6032c562914f175e02045c0808f171a15c407a40cb800a032c00040f5976219b430d86130cc629c2040c0050002020456280cb8322446c5a44081811e2e340a8858b0b1e03c406580f516e608ec10e8081239204840ae8ee1175d032e0028001169241ac0c9830317310206040808f171a046483b8b5d05fa00140a880310b16163c11d821d064a472488f87b70e5e413a040c043007e03da002c08f171a0464119822f170241dc5ae400180022ebc0478b8d02a2001458780ff01022b14041811f0dae016437f80e501962e045b991c91fa1020e0478b8d0b12163c17b82fd05f62d745cc827b040502060028b0f01fe01040008baf011e2e340a88119006216242c780df00b2047c17b82fd16ba41dc1018b811766427c13086111ca10166020808f171a054401886d7213e1eda002c001175e023c5c68151023200c431c858b00920164040872f0dae04840028ae1007e1adc37e808316ba0c7c17e90db023e2cb407e800b03e207d40978ac504c62e04464857f21820d6a097c58f0b1a00dc6da408380022ebc090803100b2023c5c68151000a2b8401f86b71136020436b8049023217642c4858f0b1a00ec83b8b8101060bdc08f80fd000e04040168b2d01122b1405282611c4e2ecc30c8b730556184414588c08107023c08c9077170200fc5c68151006216242c78e3d04062dcc5d98261057100160008baf0242020436b80590092023c5c68151006216242c7812f170200145ae803b1f2a2cb4080811f05ee0bec71e820317322dcc5d9826104f62e2c562889b0105001604086d7025e2e040008baf02420164024808f171a054401882fd21b6047c596800500163e5435b80370dfa2b1413181f0825f01240478b8d02a2046483b8b5d05fa436c08f8b2d01fa3e540359153222a04ea090c08f171a054406880e501b2037c0718b8115c22b145a480f5010e2dcc14f80c8810300045d786ff0102039406c80cb170203de5708b73018b08ec14f8e60810300c40008baf00b2023c5c681510f6e010c5b98005011e2e342c480811c7a2d7417e87d28103046431c858b05ee0c7c81083251bf5016621c8449087a10d45d84001811e2e340a88119006218e42c5805900022cb4080808105ee0c7c08f90770da21b5c5c086c9018a2b8401f80d70f6e40841928dfb16e643a40b440c581da00045968101011e2e3404082f7023218e418f80590b1640841928dfb16e60cac58780c51c262d22062c001165a04040478b8d01020bdc02c9021023218e418f858b064a37ec5b9832b161e010c0a8811f0db2) (ReplayFast.packedGroup 6 0x145427e81a712e104f606a81c102662b9c0528ae30002000c574858f0b1209dc56b85910b162b642cf813d0cd22a8209ec65f15d104ce06a81c1014a2b8c000800315d2163c2c4827715ae164401b80d10b16116409e8ad102662b642cf88910ef6472456e832b13e504f622c800101aa07040528ae307fa000c574858f0b1209dc56b8591006e0154068804902c21dec03e8add04762b642cf813d0e9a104209ec1d900aa014c38587010efe083486983530b7d04ce0258fd10ef64722052c49b0149049e24e80a4814f00042048ea90b3e2d4a052c58b0b1a44ea02ec3fd0845016e3848132800703842c18adb01c607045c14001800213cc001405785420322002c0c905422e9a001c1690b12162c2c780a50006088c0028057177e017411a823104562e145bc827703721f9c053821a80af00140018223014a000476e8f4702d217642c4858b0b1e163402d823100ae122420c844f024e1f9c19d821b051e04f442881ff04ee0c4c8b7413d95de2d845ad8b0916be15ac07f81a703e9049e2c4858f16ce09dc76640578006016c1158005014a000476e8169024e2ddc2b58056824f05a4002800300b608c40528223046a04f40dc8053051e049a0dcd07d218e2c44577413d8bb216242c78b55054e2142093c58b0b1e086c14387e7064a0cec0b480c5014e2bbc55a8b5b16122b5c0d383551bca42ea053c5890b1e07fc86390c31f2616da02bc0a700ae014c11185890b1e2bc45b38ab71d9a2c2c0c8885103fe0bdc1308d890d861bd458f81c7034a069c56c810116dd029e02b8053044616242c7828f15e22adc766885103fe0bdc1308191024d016e002800300ae014c11180a500023b740b485890b1e421c58180a710a207fc17b831304c22e840c9805b159a049e6c490fa820303ac092405b800a2c0c0b480a50006000476e9087014e21441898ba1032616242c7858d091209dc20c8b67089e1f9c02d833f0869029e029816900023b342208b650fce0cec143822d064a0cfc5d58b87162e069c06290bb15d21b840fb86cf166e0d540e58acc80bb2efc1188b628007000427b8003160205a485a80a5014e0d5c0008edd1776038c7a38101166a01740e58aca80bb000c0b480011dba3d1c85a8b011776038c05280a706ae040459a80310d6e1b4c5df8bb720021bdc02e803d0322405c80a81c7162a03f40248f95225a2b9c0d48ba8814f01740b480011dba000c5dd80e3014a0d447a385890b16163471f844f091a106427b854908e6122485a8b01096a2b2c25b81910ec21f6c35d405d80023b7483d81688007000476e81690372070c05280011dba3d1c100812702d2000c239805d014e0d5c0ab8351096e1b2a053c0011dba3d1c05282010b1a1624001847309ee0174053841900f201d41ab812702d2055c0e590f9015a008415c803102021af459784fb09fa04f458242b982ae2bf45758acf0b6610dc36640a786ae05a40ab80011dba10a457f80310d7901760008edd02d210e487c890a8007000476e81690572000476e8f47014a049c100800306ae05a40ab8351014e107c25b85b90d6e017444d87650a4212e427b8afc89733b7427b848d15fe2bac25c848f0c222b3c73d8af28b730d5c0b4815706a212dc02e87650b71107e0008edd09ee122457f8afd091e43e456740a780023b747a380a5024e08041ab816902ae00c435b805d11361b4c3b280a70b72122435e8e9f0852196c25c86090b6a107a2dcc0011dba442456440a782d206440538007202914860c39102896f00c4019802f0daa2ab21abc57b051e422a001c16902ae000476e800306ae10a425a8761086f1dac88e442989f605a40ab80011dba2ed402284fd1626057c7b68b3302021b1c57f4101830a04021abc0011dba05a415cc0d10872242c04391068007055c28f87690d6a000c07180e108722ed45c18429018a2aa2001c51f0eda16e40018bb48403000476e81690b12162c2c68e3f089e388c246841909f613dc23984890a920ae44858200857300042c4858d089e106424484f71dba05a42b5906d0df22b22100c1570a3e16e43a28ac915fe00bc0c887db00b9049e0b4815700023b742c4858b0b1a2ef484380e3024e38fc2278e23091a106427d84730b71049e0b4815700023b748438127159a2ef40718f471772011401786b70da6029427b86bd160613ec21a901502be03f409e4127977201140b480011dba2ef4071908702ae3d1c27b8b0300620ae2052c0011dba3d1c0b485890b1a12dc09380a504022efc5de8acd210e038c27b848916061064018844f1772011415cc6bd0d6e10d4369812f16e22cda100c001024e02940b484b71dba3d1c2c4858d09ee08045ca8b91157a2bd42b580e3091200c420c844f171e011435e86b709fa1b4c5868b71025e2c8a100c0011dba13dc1ab8127014a19bc0b484b71e8e0ae400084f71dba05a421b8bbb16022b2c07181cb04021adc86286d316e110de00084f71dba05a40dc8665086e15ac8368ac90912072c87c9009218a10e4080c101216510de00084f71dba05a41008a5b01c610e42a490f915910d5e33785890b1600c421b8b0120ee199430c86d88573000409380a50cde3b742c4858b007e0ae43328897114218547f042b995962b9c24490f8840305a400086b700ba1b4c3a2915716022b2c5b881cb1669)) (q (ReplayFast.packedGroup 6 0x17c43141f385b607da0ebc1f3007a080401c90cf0572152c8db88550a9e0ad40358069104e211441e884f10921a74752885f0efa1e14744880d03ae1f54153916303de20cc50888208573080401e8039219e0ad40f9806b007601b415c85351d82152431d866d1c060e944338845107a21246f38efb0c8a215215ac20103e600f415a88670d2e0bec19f85351bce220219fc66904010bee15a8867040200f401c90cf1daa191417d854910921f54422883d10420edc77d42fb83e60ad415ccec510cd0ad60f9854b056a1a7442742b58402152c2a7803d0072433c76a806b00d2085c410885f0f0a20340eb81ef109e0a9e01b803b108a20f442487d509b6028c257856f17f1088e02082b4842f46dc42a420183e6218c34988670a960802105c0411ded074e7cd82eb03a6085c6ef420190c607cc34d884e83ef16145cd41f390da1fd40f98e8f079e0fac1f687d51066209c1d882e11eb221220facca71812062c69441f383e6213c2a5886683e701ac0348567039e00dc009801100de219c3ea81bf0a9e21240bd883d02e630145f384750146349c406878509ad072e74085d30f75071e2f88dda823f047c89a41c18f3e0f0a0b4c63b09f1058e6908c6319d904fe231854082672f4c64f8187191d049e0aa8cbe824b0b8c5e4411f85c6472a081c04b008e177c15740e78b22448c20740bba05e3fa486d4085938602061ed89b080ab2db40e240538cfa1a041e3405189da18f2007c26f1e59002e17e8cc8800b0014005800303a22c1a005c003000a15d45834005800a15d40e88005800a000c06880010b12163c0058b4d01b2039456a8b3d010e031413b8b3b167207cc5a8400b8006014458c810300aa001408f8003163200142c4858f00162b5406b8085167a09dc59c8053014a003a029c58f0b1209dc00084091d322c640058fc31fa228e47cd893d11620ec45a0804f84f202da007c00100062d2c1fe8b51009e014c01a8b3b14de076400786ad0eae1c1487280bb041501460018051169a453c0024051800a000c028805301a216242c780e680ab0014001805100a603442c4858f00aa02045a680e781b2039456a8b3d0016020c13b812501cd0206002914f00ab00140018001081216242c78081024e002c56a80d7167a09dc74c8055030202da093c081000a047e01090a08103000c58c800501a2176431c8b4d01b2039456a8b3d018a43842de8b3b03022d041d0811f168a0d3c196837b13c1015658c8fc30b12261a005c0370b1e163409f4005800a05a4093800b01ba000c59e80d1214605aa005c133024e04f40408169000a034c00180d1000210242c4858b02c6002c1928fd11bfa2c1c56a8b4f16a22cec5378b4b065a13f45a28a9105423c7478d9091098223fa005c16302d20014069800301a2002c0628dfd15a9002e0b18133024e04f404081690006014402a805301a200040e08dfd169e2cec5378b4b07fa13f421391130eaa002c86b41c182c605a400180d11bfa2c1a0b1c133024e04f40408169000603448e48fd102c6070433781c7167d07068e48fd10cde04f404081c1122e16242c589f513ee27c40538434838f162c5a78b5114de19944fb41c185f641da0b1d1c91fa221bc0b18e38827b18dc09e851482c7058c0b5c63715f20002099c12702d2001406f800301a200042048637169a07540b184f8824f049c00280df00062d340b48132824f03440b48d8f024d04ce0b58132824f116400280dd01a6000c0688001081216242c58ad5167a011c09380c5167629bc0e0877b00763a6444741c196a22c1c2c58b3f239219ac195866113ed05a62b9800501be000c2ba8b4c827b11447844005800a000c55981690aea04f20b4c001081218dc0b584f8827b000c559813381a20752002c0031566034477e400380aa000406d80d5000600144858aab018a2b3455b8127158e0ff42cf8133155e3bcc5588103033e04f40b484270dca215a0b4c127158e13f427a8aca827b001406d8133155e015448580d51556000c0628ab7159a049c563859f1de62ac40cf813d00020ff402380d10c72162c556816909fa2b2c22c877b20ee2af418f91c9156a0bf419589c882d344443d5413381b60014001890b159a035455580c5156e049c563859f027a011c7ca8132827b00042c4858b007605a44474133800a036c00180d51556031455b890b159a049c563859f0bb218e42c58ab1027a2afc1d08a0306f604ca0b4c591156904f600280db0006035455580c5156e242c5668127158e167c00085890b16431c55a859114c104ce561805785423b2a002c00301c603442ec86390b12163c01b8277026610e42de8b61008e021c0628b9d16ee00140b48b33074204f4090805706422bfc5d382ff06f6068c49641698b1e162413b8b610d522bfc7dc826122a904f607181331626000c21c80c516ee16f45ce80d10bb218e459983a10312047c5d3834f065a0dec467411f810e015a002c0e30266163c001858904ee2d8421c80c516ee07640238037010e397407e85bd00a2034437d86ff0dae047c589813d0009047e5ce8037025e048484c8aff05fe047a09ec05301a20cb480d41338b1e000c2c4827701aa00042c581c115d22b5c2c880a502662b9c09e87a915be05a4097828f15a619bc56e81a30cca26120b4cadf15ce2b8c31b858915a2) (ReplayFast.packedGroup 6 0x1c4c39e85f50472028c17c868f0baa173413581e903de166453142fb8d12176a17cc1751cbd08e634e81d30e7a194c32889e914820be46cd8a05207a0bea0fbc7c90e7a0dfc316823883a7074c2ed87c909a607dc2f1858b0d36290c50389bf1e56181433389ea8bc71a6c2df8a6a89a71f2434d85bf14d6176c0e981f70f921a6c33e858b1486219450384e11e56095c31e89eb05e60bc432984d30c0628d20fbc67d1e461f2434d85bf0e7a290c53588f109c2162c0ba8f3a83a7176c3e4869b0d3a29c42df87130e7a159c345865109b647ec34785cd0b8a172c30287a30eee29ac7ef89bf0d1223c41d281d30bc6281a0e9c689074a19dc50881d31ede275c4f589a505b6378c0fb900e8bc705d411c45db8bb6159c3458f6a8bb7176c34b85031489176e2ed87c90ca2136c34785cb0f461ddc3b385a7083619a428b84fe8bb71a5c3e485bf14d9175653f8a048b87280c0ba88ec8b7f17f46fc4239827e0e0431391e883bb08e40ee41fb877607ea2dcc679240114be297866883f707ec6ee825122fa461a10ed1ef094d002e005821c8243002c09045b380163a5a2d7c00b1d35168600591d08b2f002c2cb459d80163de22cac00b2349132e00584ca8b27002c8a145838016451a2b5c00b0ef514860058f3089cf002c79744d380163dda25cc00b0bb512de00584e68913002c773447980163b921b4c00b06d111be0058e6888d3002c23442d380160b4a231c00b1cb9116e0058e1488a3002c6fa402d801600b203ec00b00f9113e340817c8873018c0e644378c8a393a218c6370c6637c2214c00b08b23a2a213c3b71bb1039e11880e688470f5c6e9441f87ae1bb2019c03308f10e9e32884d28143191c050408187c60202180c3a706010dd62548374841f17cc10743e78d361e9a02ec43b00b9017e237805e83a70f9c0e9441981de37f21aac0d306a90a462708290882305940b38670881f19ec7f743c587ae468a1dac67b0e1d025e2eb809686e7179c89e41fd863207f209cc13907720edc4c6435d87da3e4219cc3b11e850bee1b289d485f3193c534858b0ca627a43288f2b14810a9e716805085230134024852b0a2907667528eb50f9d02ee0ec80ba84b3128c2f0421b830a436a10bc50b1ea504460af811106720cc20f1c2e31f0900462d3832f0b1619cc30b801103c638920ebc4991fd504e67d788c4824b110c01a80e302aa1ada08fc08902f501be32585f9084216d42d0875d092101ae1a68f97069101a6114832b06ba440409c4025804a466202fc259018e026201dc00b007500f6005859280771dec335403986921ea41a540378016012475b4011898a1852005c0370016047c1d280111066075c40d824b081e085c32285eb0d0e1ed47368def10921eec3fa40378022002c01e81d71daa26f44364011807a21b43d98011001600e401d8de903ae0b945c983bb10362034159805f10bd004600581d7007200ec6f483bb1b1a01ac034801101920734037855710361f543fa8841017a317401c8037178a0644617406f801601a40358039007637a40e681d70776363440d87d5104e1fd442783dd037e35941c582fa80db2f9c00acbdf034a2f02005c12510ce086c40681d7103620841da821b052246dc0eb806900da002c16a82f9024a005401d806f056621542d781ef10b636541978e8f078a0fa410c42919042002c0928867043620341da91b706e5086e0eb806900da002c16a8125054e0f1c8cd406f8016217a00bc5df0915004e3518f7e8017208401e886d00da01ac02f8377081e218c009800b1065004e8db885503ae01ac009801500da005c42d832f0b4e08641f482eb225e0d2200bc1d710360054036859d0436104441383530521002e33f801700de3e0400586a110b6213c2d385570aaa10c2005c1d710363d5412591b710aa00e401d86010b6241bc541880d0bd6161433a873b1d861e6c2ca845b00161784136861688230fa4763440f824a219a02fc12500bd0cfe1978eed1d1d0a46103878c833306642b4856d19490666665856f194d0496344819903ae0f046c6861710be066419f8ed505f20f0409283bd074a075c40d880d05660a4219fc19903ae0f046c68617067d0ff60c8818517d504960eb801500da3a3c1978219067604920eac5910b8506660cc81d4867f0cfc42f437b89b604fa148c1d71036216c419882704960a4219fc54b10c61a94427419985f21ecc1df833f236e0dec431885510b61f544108827101a190c2d882db06a606621bdc06d03ae005410c832e86e7075c40d8855104220342f1885e867f075417c806d067e0fa467742fd85d60d3a17dc039006e36a20eac2fb074a0cfc1e181810fea00440098179104220cc03580690a96075433e8849109e1f540df82dd079e00e401d81771a2e0dfc64382fd0e7a3474359880909b2150219fce8f05f10bfe3248f8885f70be40eb89bc8017002c6df82ff19810be601e886c840319e42ea403d8402219c01e854f107900f68db885505f220342f781d71036091c2c286050cee00e401e854b109e1a6c43190cf1092211422f8e550f450be68db88550a9e20f42f6858503ae206c30286770d123dbc1d288330faa092c2ea884885730f641b98e890f961ee215ac3890bc1002e17c800a854f075c0348037007601b412882d504fd080634186931e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x265a482c02d05a6101a44bd0a5047e09d4794863c806300c401a802f17ad03968858fdd112d036e06d80e48f2701143c9486d90da31fc0a58c9c920324040d1819f1a01240669b81a719a523fe42b895e9183230485c8a6491f7373c47d4203845a080a47ec2a1227e47241f740db81c2036a072c0db01ca037460348fba01639f429e48d9872a18f21a0c92b056624820f2c1e506820bd2310ce990c42267a467c001050a2aec5bf8b870bce2d52229c4b10966287a0d4c4531d4d058e0d4816288c7045c23148c98b1a3b7a460c5bb152922c60d68d1e9143314c0d28cda912300d40718890911f0104447489f833e3552419c0e101c636ea383c0e11065058e0b18707189206c46674235846a20ca420c14f10811e9e1c3863c846b03943d3422d846a08b411987451b39226627a8ca4912b034426b80da84071d1444a41e183c2080c44bc58f0c791d1682e8744912b08bc11b8d989123110c755488f808a010c67e423b809608ec03e488189b62fba42fcd6b1a72067c68147ad90be1eb2093c6c5024d21be67081a71aa121b60a8814f028e33a2061c6f5018502be87a80ae90cf301c3068c0a90c7324c3068c9690bf217c0d0819f1851217e63f81ab18591c2670e85a683531c1c38481a9034e30d242dd14d07dd21563068d068cdf0dac337484f9832183460b40db909e036c0718c16909f2ff406f8d6a901b203462e80d317f9036642780d910a9215e25984b112b9036606f80d91785215660380d318d1213e06d80e301aa2f1a424cd2b0c1a349a422cca50c1a32a2420c1550292320241ec79b00f920ce7e68fc718e507160a78e35038920be6b5860d1add209e65c860d1969208649c83d512b5206e11f8243063d203606d80d51789202e434869510e1103e3518a55140229243e98a3d13ce16143228659081d1eee3dd86418d3e19023eec6090fb91ee630487b88f371e6c42947f5934a0acc4df46f9808e435425286f88fcf135c24d849700c21be23eeca9d0c9a1a6453b47d5903a0acc40747d3929e1a8c4ac47cf8c121cde06587368f7729743528a768f733ba4351877a8f1b053c3c647ad9856321c0d28c7c8f5312b451847a781ae31a23d1cc570f43069466f479b8d4621a23c9c03f1885178e13185e28f23035c06e8bc2826f03fc09b478d82a6051c67a47858292055c642477f8b1e18e48ac831e8ef7267415989ba80ff01fc83c46d381e6135a092c6d302491216832848508b213e23b5c613184d1da63098ccc8ecb02fc4e1475d8a7a13ec3d58fa91fe91436229850d0eaf058429e47558d0219f434b869d0d3628743398a1a8ea3175c245474d9812063c6944311862218f23a2c7450e9a08d41138dac8e9b1d146d0822b1b6d1d16114823704663692218c511086112de17584b68e5f22cc05189268e5704cc0ca87ac8e3f183c671471d8c1e316238bcc611a3e06ac67547139f662312387c18d031e2f2a099cc0102651c2666c8d21034a3142383c707035e068c0d68c368e0f058c0d0819f187d001e14580068e0b235c456817711cd1c0e49789d1037e2312034c14b00d11bfe5e28c2f0316312a37ecc131962062c69946fb8c26289c51984ab14b11be6203858286fb0df439e86b30a9e366c47088e51d4a239a36ac6f30d120e9436a82d9115a153c473817706fe1cf4359854308be238237bc41500591bd614383ee8de70b9446b46ed91d21a8c47946e591de23c436cc6a511d11b5617186d51f021b641ed83d311a91b6645a83d511511b561e782e305ca22ac46783e11d1e237a366cd271a4a15a42848d288d97136c789811c8d8f0b0c30d45b3808e16ca362c15302ae056464e46c38bae129a17cc2f922cd072602081a503910be617c8ea08d6b27a41a98a708d5f312c68d81a519a51ab625684ae8cef3244690819117e1181601186048ccf05d409f466592062512330cd530ade34a2328c4b3095d193e0c581871941149622485248c6718b445791dd127518b631688d902e6284a316c17102ee2402313c6271aee15a46ba46278ade15b46e0434d8092012c1a6460580420bd2301c4f5208507de0ba83a922d607da0f0c1e104051736170813e89fb13f46018d79032e328227ec5cd032613f22f9c4b3095623f22f8c90911f212b447d419d8cb206722f3c2650bc716444cf43d987b2184c3078d5487b334e43068d3c84030eb410043d187b20f42015c02b0ada15bc6e2402b9b0e15a46c24029805200ac17a4201849217d410045db8b22111c7de45d5854a12642f045cd9842330a2e1c2e703fd17061b2866a8b3301c41b744fd994206545ea4425832e2ffa106c67922e900362cf85c10f221ad43818425001a0832269c0791e8910fe295852714b5102e121824105090ed68779120870b01048ad843f0d5d0bee0a6843f09fa147a17cc1e30d5502fe37989af07aa26c202dc5890c7900263bc877d1d120ed2003c22708161b3405f80070012016a11cc2e102ea0e120fbc17503ed074e0e9823904d608e42ed82fb074a074c3e485bf0a9e289447684d31ede28444d089d30f9216fc42e871305f21a3c2e68597183e2982269c7c90b7e280c2e181f685f319442818a3e84d7185c30a91ab0cd200f622c803c8473176c34e873d11de08e44d18f6f203e281474689d48473176c3e4869d11de153c51382fb074a) (q (ReplayFast.packedGroup 6 0xc2202dc6090dfe01cc0be866b0a7219fc1ca83e91c06009c0ff84eb00b50c2637687b904bd060e3358539004a116401d8609061203e412182d521ea43dc7328182861300ec74783091e7e23da184c66b1d1e19fc04b8285081613ac33583091089101e1c58708804b009401d867f0e9e047c3c78ff70ed60dd2080c089071e05e2012ce8f03a200ec2ae84eb004a1b0c0808374804b19fc7fb863d072a009204bce8f1e7e00ea012c66b0a721d3c2ae84dd012e00940c184a70046449c3b18406807715c401d471384e61782387cd990c1a365a372c3fd1b51184687786e50bc1139e41783d9109a061430843938c7218dc244403b909e13d401d41df9f8621aa01dc1df0aba00ec27383928dcb09cc6ff44e7897a14e429b854f0cd60dac41e439383be157401d849f09360e4c747440f81c21e421c9c4bd072614dc2a7866b0f360da21c9c539097a073c1e784670a9e3d4c3728487026619ac1b78edb00ca102c1c98e650e26103c47943938a9e119c37281330cfe26f4456902309ce1224304863905e60e4c733885508d609143ea84688dcb0f1c1e68e192262118c0328cee8077217c0e8853703be15742a786090dca1ec4858803b0e1e1f4a372c85f0a6e077c2ae84670cfe3d4c43184a7009a1dac33f885f1ea61b94431c0472056021c23146e583be153c0e88f530dc9217e0ef855d08ce13cc24548559cca399c1674583a1621b0a191c3232262160a427c1df0e0f153c3dd42358e0e08d23d0c9f5109e06843d0484f98ae067c62247a98f52288a424cc6d1a5606ac67b470f8d861c3c1bd48458cd62024677480590061a7c402403b81e2395c032803a878b136c1e241df8ae2077a3d1c7a311e11dae078803a83bf077c384c6890aa11bce41783d9033e1bcc37ec61310a91bce417885f0c1e1bca372c37b0fa51b4e0c481851991077e27a81de8aef213c307876a854b183c68a41df83be18242b882a50da6077c2b886090aee0a9482987e70b8613cc4cf900b11f61bf413a859b0e121b94413c8271182130444c8862904f219c424818b10891b4e4cf900b212a3a3a2e1c06700c614f2152c1df0ae2402c30485770cfe0dd42ae85c304b2024c1528e8e8b87077c2b8867f201618242bb837523021b4c413837b1142284c2e148a1915e1a94459482783be15c4751457788b215dc3e1c4d30a791da6413860f0ed11e8e34f88f28d5f190448f86a51219077e27a81de86fb1f0c45081a1033e31021bdc2450d5e0dec1be87a285b3011c16c47e784f245ea37fc45909ad1bf633f82d705aa09b43d880991ea6118c2f046f393e60f62369c3750e1d1abe309824486fb06840cf861318890dee30989f4848b1abc12281a1033e30e2122cc5d0356339a0efc537048a011c0ef82d981d600ea0efc24513c2127c1ba89e1048a3a3c1bd867f09d618f412c8387054a02440ef83c2848b14d44f08e8f06f614dc33f860905b209141678e65078613ac31e83070cd50916304867f0a6a14dc4f08e8f048a0b6631c86370d86135c36980610cd63efc244424593c23a3c1bd83a50cfe1c3c27584f30c7a0e1c1e19041060e26f48d882d90a6a14dc2a881d11d1e0f3c24685390c12017c3f384070556091437e837d0de51bf606c85c30c2617cc37f83fd0dfa462c5f049f599e631a40d58d2693e7067c68a4611904e18443b4440781f6280a1bdc53506f61c3c0c0855086f72784747867f13e63dbc0c084eb09e618f41bd80470946129412c885b080e094c2ca437b8cfe3a3c4f98f6f030213ac31e82d9079e0e944fa88e711ae1c141bd88e493eb19fc29c8e8f13c227cc7b783c1030213ac506853503a227dc4fa83ef0f3e125c42649f5830213ac4fa4a0d93ea286a4fbc67f07823dbc4fb87b1141a286e78b866a941b074450986130d5e05c4316817309662832509c9470966253a501c45b0cd527de0c08f6f07de27d6404866a8dff0ff437f8ce7221e346a4f9c5350aa1278629a855c909b0f6441789e1030a183c6664375909a0dd43078b8293e346bc1e449e19a7232d40c28d6a905f382c41749d389d613cc3a8863c9397361467981ad1a4d097e4e5825f179e065465949cb9ac62ff40cb8c9a800f052c003425f8322064c60a41df84be0fbc0ef8ed288d711ac04c49c982fa04ca4e2c4c11132325a1fec9c507fa061c5e7489983222fda2e1c5c30dee2f640c38c928def06140c88bf28b87349c603818b113111a623486f712090c8e2e1832292d30e2c1e448ff916e0acc45f486d8cfe45c23c9c79312ad118e31c863708c51e4e34f89588e57215c47f84ad12d1001e1958006845b01043c94203840608b46c982311b6d1c2679287088e1f058443641338e5604cc38791bf190d27161fe8c8a936b2fb40c88c8c936324e41d88958934324e40df8a00933f01ec80944c1830a061c5ee446589822acc2328aad030a2ac2496c051061e24b24c3c8f1118a0d4c468497182da392c29e46c3a0ea1b0a1dbc3a9076e28224b5c1551c810a0e2ec828292bb3fdc1c591d4921f09bc2f048f78bb20a02436c67f21cd16ee66281851a9116d62dd85b5150d2106304890e8be7210443645f18c1217c42f984b111ed246e6548c0b031634aa487c90f123509c613885e0927b062c603492d82ce3c02493c3db1d790cb66848dbd065a369a485c9b50566) (ReplayFast.packedGroup 6 0xeb44ce477b8ef6296242bc54f0fcd20be33b84c123b245ea33bce752125193e33b864f180606145ea418b993a2ffc0c58d1c8aef0f6441781870aed035e31d8856800f035c003445388a6296244ac46f12091a663dd869890df15bc63d485f8f0a1e34653400d84560032255c4530955147681f8df0895728cc2558a268a33147428c8a428ea30004204875090af14841d1483384ba0262188c8c114c62a7c538428591ee0c4414247298c720d8c19046718e5219c2406c8331395017642b805c835b20346948d87035a33d242ac5891fed21162b6884487cf3a441f3484d8ad233ca422c5691a4d20ce41981a3033e343a419cd4f034e337a413c1a1033e30f2406cd1110dd1f462b78d528f5724bc4ac83ab12711ea63d487ab07720ec44ca47ab93560eb450c47a9921a44e445d47a7829a1e9a23fc0f308fe104a3d3c15919d1035606a8d6d18d635dc67a80071abd11fe796847e8ed3237448e83af11790f7e45f876907c60f7c454476991aa0f7445a40d58ed2038406a8c748ed335b406b8c6a8ecb3ecc7da898c8ebb03fc30d436b86da0daa3a4c13911e6269c1d989d8812f1d2404b8993077228223a4c8d7116e0ebc47944c98992131403e407980f23d5a2edc2310bb51d1e127802c8e8b3e7478b471d94ba28041d589d08a6712ec29987728dd7279c3758a008e1f28140ba8a4c8e0f29c44f4835313a91c0623f861a87cf0f9c53842fd85d60bf41a441d781da075a37fc16d1ced0bf60b683711d66392c22d82fc8d9f1b3c4ac46fda35209fc12989048dc7335462681a51a391b8622c91448c3b116430e46dd8002111c21d8bb88d9f1a844ab4699802629ca2f8c01b0032011c024817b08ca077c3e84533a282129a298ce8f0ac114a6179838d0b390b1e0b187f6858b0b14163807c8a0b019403082cc89830b24165807c893b20346b2448387b6282221fc47d0c350dae1b5807c810b084c4aa405d92c212ac4b640558c120154042852b00ba1eec0c082cf218e18e473287b109ea0f0c8d0831e82030004204909f16a22ef45668b371ce22c5a05dcabd15622ab455a80bb156d017602e809c810b217c284850b0a0a040433e808500aa3e2c435892d0a56153c27987e71bce169c41385f1108222b468a889f1b150a6e76c829a881f42fc52f435580a61e9c1e343478a5214b487a413587ae3d62042c60900aa1164806854f010903fe14c85e0810b182402a845910aa417a02ac05506ea021407f84590a66002c335408580aa0dd4304845920ca13d408090390a1602140c081351e7e3a3a09ac5d9026a3cfc15440858c6e18e4304811708ca021422c85d909aa1ea41a34135813a16242c5869d108a43245c341018a561eea07fc6090f7621342a785590611039e3528956817f02fc551876481c703b437f40d1830a32f2034c06918ce33c40d58d2480d301a462a81a519b901a60d0819f1885016e0348d5c802b061400a405580aa182402d88aa80bb1a6434e843e80b7017438340558a1613d402d9003105e015422781011c55016e02e805b09ea1da429684e10a5215dc43583d903161d740e888a080bb074428580ff09ea14c430484fb01c620bc073805d01a2183c09a40d18e8a212202ec609105e41941aa8bfd1a36326c3d586dd0dc2226c3678747081e034420588951eca120c246849d1ace01746b4440fa21a11cc37f84cf01da12347e48c5c86ab0d543078d2a86ab130406e840f06a913063078c0a881f183c605818b19510d56304860f181632a43d586dd0dc2226c367910d214e11cc15986ff06aa03b463640e799ee183c67340e389ea182402a80e3026a039c0cf81a50e8a1c72073c609026a103c0d0860f01cd04d63a2824481cf1d1462340e389ea1824298805520ca04d202ac4fb00b6139c3b488a10f561b8c36e87010e92015406880e101c620cc06d823521f2438404391071c0a11cc1308db901ce1c3a02ac05b09f6228402a4135915a1b9437e81350c1e130237ec191030e183c64b41358c1e2fda02dc6fd00b503fe282886a80ab03fc0a7805502691d1624f87449157217c26748a18a161bca3d4c745200e11ac26742bf916622d445582bf1151087e10f87a8824f053c093489987a647c2151c2251fcd051e04882a28227051c81341018226040209bc147026d1e160a787848c6b18d479041db8092076a435c83d02f9219e49389ee810b15643c84081810a02041eb8a0a90bf156442648558ab21f3a427c3c121c121362958e9123ae10fa422c6091c421a743bd474581da3d92101c745040520f63408f7c901b300c1318d568e3f18d431c892c85470a8c70d45b58b6a1c7a3e1cfdb216243e487084670f3d1ee67eb83f68f5340ec11082e70635114e22987a88f2323d434e88e88ec705c40b98a148e3f42dc545470994561a7c51446f78f620b3a2eac3c9078e09ec18f44dd8baa024a25ec4590f85103e38f8cd2802b064400a440b881e2032203c9b111590c262be84ce854b26d40c3818517a107fe0c186130dc9060e0c18c930dee349a0c1c1830dee061c5ec4183927a3292012c4f50049025e1d683b1134d00ee63b81a51a1500962b880250e0e00ea02dc2a51a0500ee01d817d0ae200ec2038e8e804b15c4304802508b24194335818300760094747809700b6153c2ae84bd1b1e05f473286090e52))) (q (q (ReplayFast.packedGroup 6 0x13c405f802b09ea1aac0be81d1045a3be40358163042908d60b28f00845b05f4101c203042b253c0e880e701a9080e0e8837b01a906660158698817f00ac06883c70302014c2a784d31e0100ae06883c70302014c01583cb04e500ae1e3854f0332034427a86ab078e060402983a50056186c15882751df20b0c89f84f709e2166c05f855d0a2a106c0be855d03a2080c4a4894d12a2251c49589390c0e481433c824b0d661172101c7a104061e142b486cd18d606ac67a4203946228044dd8423149102fe747806b87de3c04084863d05da018c237402b8332034427a86ab078e0604029817d03a213c42af85610c36422421782c90586024c7e583f502c601ac05f802b129d06661e3854f01a213d41e3818100a6080c24b8ef901a2014c27a819904071aac454855c83330f1c06884f70302014c24d84970bc209c41278f010212018c37e4127890e2582068c3c7033209ec13c8455030209841da80d10d3103565388a4114b21c3c28d866081a30f1c2a7805323023acc038808d212625843e1817d04061564093900b0f6205040e880d1042a184c1bd894f01aa228210ac7070c4e2962068c1d101a21e8438380e70c01080e04683c70f8605f40e8855d231a364402a850b08a61e844aa41279d6601c423684a10ab2402c74781d1024e08d40be83ef21ce1654116863d069613bc1698cad0b360854273844304061aec38c83110e1e0af469e43b580a606641e381810e2506660e8817d00a60f1c22a83b503061a642a784bd0dfe06440cc818b06e239dc3d88f9c8dff074434c86ff03161e7434c899f2016009416a87b10e0d12f60e8817d03061b9430987c503a205f40c186e5078e153c229817d0d32156425e47c590be06423cec55908a512f60e889710316107620e84d0876b1a640c0854f099e125c2ac8ef9097a1b940c884d10577183c15d427384e60ed430d44558c2a0f1c2a7818100a6185c1658ef90f3a1f1476b84551b22157246ec72f1b861e14422856911b9259e0c889638332060a460c8c118c125860799180834f05c468f81a599ae069462741a3834e068c66b49459af234340cf8d448337033c0cd80cc8d6b1ad44984941890e418a21dc43b088a2eda1adcc791a1a06ac6a241998cc60d6a06ac0d5033116ee4a085bb0312064c64549419ac632cc0c28d34870b24041c2493f837e1c5a395c72b130124d602a8024923b1a942e4474d930224fc4bc8925116a25821e5c27911f60f2a397c91d0e9a06540c48bf48b931cbc4b18935128217244bd49299176154248dca5b0c66198c69f472f8e5e258a486c97f128a259c45a892891ab2d3c59a8187159510be2178514917713dc8e1402d8152119c81284a7049e01340164289851222ea450cd6d0ad235aa437ccb70ada326a42fc56914b1197e32f84d0909b19f405b81c30c791f464e089c30d2e26ea3ddd04b0aa11bae3758a5a8f1b1e3446a469987ce228233dc2511e59193654e864d0cf5105e3dd869914b10cb642f832d1a1a0cac6d741f5882e13e20c8c19103e91e162b7856d184a061c3e844d1938a246a18bc1830ad215bc0fa405ba3720c5c26840078c4e016c2b7856d0f0a21bc003899481ab15bc2b681851aa5016e31380d50ad2198c02d884c91f7153c22d4007800e344a369c0f10da5217e1968329064e33ea369c00f23010ed607983b48c03296c36989d0884b18048bf8424851b217c1468bfe915301e409e8f0090bf06240ca8bec8f1b24340c99188884b10946b8428d831e3472144c28905191e1660b8d39030e35aa1c2cd6917fa35946b08d6d19ce346c6ac802f064e08a43d383848d8b1a048e244478f0a111a0a9c15313a111363628bfa888f1e3442f814d18fd110e221844d1b9a111c6e3419183222f6c0c38c94832306440c28bf48d8b1b145e6818719111b160c8818517d116ee47d8d1a889722a42dd44438892110a068cd4301a235d2093c1270d8a112a4cacd31030e304249ec93d1af91e9e0ab87a6923b35f448e8d4a931b03c48c0444b9aee05440aa8ca68887110c2258dca889b11142268dc892db35e46a281851985054e1d48a00829f053c64f81531af9053e0ab814f198d16ee2dd8d7a927b47346a5492d964e2d0c0c38ac0923f42b45a04425884a327248ec18718452436646818919390a361468c6e91f7063464d48dd831e301a454c8a90312064c64948a99a4e063465246d386a6279a255c8a90da5114e255845291ab34fc65d81851ae123066188185189d22f617083769177368c638466789ee122a007c0f1001e40922ccc0730b310826030820886ef136c333434d80ca018c1bb834c916b0eb412480a30bea37aa3b2cfb30eca2732459c3691946367c03e43b7876e27341d889d888b702c40cd80b2869f3d8c2a14349869e0d24725845a8c03306c8af8d708b73161c30085b8915f273c4f28353149d1f7671d8dd683e719640f9470d949a169634f8a4e8a8b0924134870d1cda37bc6f042a588be08041d682a485670acc4db42a58c3e18a4312862b054a151208ec11d040e1692365cf8d054e3d8233dc7dd14e5174626d864b08423a4c36587791d0e197c6ea42a58cf617420c5c2a5031522ae81280b2915322a40c4818d195122a664b81931a55228652d91d714b11b4e6a686d31afd20be4178616913f42645a0489b9402) (ReplayFast.packedGroup 6 0x241c08681d1025e45841b885f32376162c2c7822104c2001404480010812185c8528af70e062ce459d90a1213e00ca086c1811ed5035600380d503a2009c0c080cf11f602dc08681151cca185416784e701090456067802701aa060405b86150d3104361c583030c36079206ac3cd019e09e406784170c3600ee2438550804f00ec34480268077009c00383bf019e1a042a791b0804f009c06780070d0240ac06a8f6b1f4600ec05b810d0d5613d41b8820301a10436067803b016e1d2406a8027000e3dac7d1837103a21a04815878d05fa180449f82171b8500ee06780070d020944812803a81ab035406783cd04f2001c12886810e02105a073c47f1bda186a013c0cf004e1a2408f811510d5026e369861a804f033c08f810d004e1544240816f0136001c3408e6f204a1b1470c8f2d072e1d240398eb31f4a086419689e71266263c4e389ed037e109a06ac417019e0f3400386810055033e00380d5019e039c0e8819b08ca1aac0688181027a0c9a0cdc37105fa2cfc5918187157904f67cd86150c2e03e48c891c881cf033c0e880d508ca1aac0ef80070c7217641d180e70d32105c1f5818103360b3c109849f0de5039e31c85d90746085409e83eb01cd04f635583f70542186c27a849f027a158a10acf9b01cf066c24f8614819f0854067894f01ce2552193c7b30d310af615e8329064e2f8c668818719c90af615e832b181e356c0c38d2e819f033c10a81e4819f0744067821501aa001c1a9841709ea084c7b786990e5e3e8c8c28371059e0a3433189a513ae1fd41d9917686a7033c1fd8006819f085434c8e8f01aa08540e886990266001c1f48371019e062a10ac1d1042a035400387b306e20d4c1cc82fd051a3a3c1fdc681070e0f2e278863c873308547478353000e0854732868107f60f2c1cc868887970d4c00382151cca1a041e583fb833644fc24f861a87970d4c3558007042a1ecc1b881d101aa03cc3008399127e13d43a488dd1c320ed623e85508733001c10a87b306e20d4c35580d503a2033c0794353800e08543d9837103a203540c582fd03a203540998007042a1ecc1b8818b1d1e033e30081d1000e1a041c383890bc218f4457817309c2157424b84eb017d0326067913f0e6a032210ac215069b1a247b5428d851a479217ec92f12ae0d4c49942ed8296056467a42bd99da2f940c38cd884e330746a0422d8c3a1d5a10ac561045a085435580070d02157c27084f504e23e842f04271845a085400380d50c2e1aac13881d10d02177c8a0816304e739647f1895684e33cac2af421583a20354327827106e2062c72c8601042a1a6c1f089ea84e30354003834d05d6157c25b83a2849f255c11ac69b12b508b600383890d02158476b85e0842b3964300869b12ad080e0e880f30c0222bc0b980be83c3178424b861a81e71b8c0798c5f035633a2079c1a1033e30ea06ac0070d02074406a85890c72176431b8001081203cc34c81072376458485e81a3059e0dc40f09057119e188448b908f0ef5041e1c58e8e81e703cc0838688834741f45598b41032e2bb2083c00701aa0e2c747855f020e1aac82b813d0c29041e003868101aa0004204838b01e63a3c2c486370302078427c90e305fa0dc404e8001081216240e8900f0c2e3a640dc87030b2241ba079c00703a2035400084090bb215448e1856101e642f48b0874906e22e245a08601037e0342079c00701aa0004204855123860e2c29840d581aa068c34440d58346001c08384170aa21a0429887731c2e119c07983991d1e0352083c007072e0e542a881a3004e07443408e170bc207b42b0847d020e45841b889d310aa109478586010e92370a0d1c00703460e2c0f2ce8f0d31068e003838b0a623b5c36240f3a2a63e9c1798f0c81ab15842af84bb0a1e129a007c2131262260c492898913d21ad416d80a0800f07440be80070eca0f0c007891f113e2c9487086ab08b618cc7e1854f0d9d003e079841701aa001c7b580b70aa219fc007861a81ab001c1e180d50d12105a0ccc2551209035606a80f3800e0a5a06ac007078607440be813309ea1aac3b2892d125208d40e8872f125a034448d88dd03ae24fa029c945034622c4675400782fa0744003805303020edc5928b410c6626840df806a817f211433040238046006401082530b39014e003868900a501ae0ba894c80a701ac0be800703a2014c27884f70aa211cc27a872f076e24b4355841711763e4c11a855d033614c43d384fb0a2a44c41f7804d0b420fec05f80d18d9e253a05fc37d127e1032029c00702fa074402980bf000e1a2205fc00702fa0744099806b8aa212042438f6b0cfe105c487861a80a706041db889e8077105c015d18101e64222003c0d1078e0604029854f09e200ec2b08e071e0201c48c0802b0336001a015c7b10f3e18144648470800f05f406886ab09ea00ac05f83c70a9e00ec02981810ac208d4035855d1e023e7427881091c0e13ec0e88e8f03ca001c4a7406b83a2114c3d0403b81a20f1c05f802b09ea1aac0be81990ab200ec1e587c3040500ee02983c7030203440cc8559017e00ac27a817d03a200ec12c826d0aee035201dc1990ab201ac3d88053078e06040688235017e00ac27a86ab02fa074410a87a101aa183442487850c0200ea035c053078e060406881990ab2)) (q (ReplayFast.packedGroup 6 0x42a03bc00108121dfc48b807b00ee030202bc007002a003c20b83bd03021a6401c817d1d1e1194750916707da0c5427a8559059e245c2a784cf0aee29c2007c039002a001c007861710ae0ef42eb85d902fa119418a812101323a8488a8ecb0c29003e01c80150bae176431c8007001e431c02b8279060602ac1e490e113e20084896831f02b63a8405b912f07d2129c2b04057802a003c8638039000210242eb85d9000e02a409080b1019202e404c805713e102e62a88f3f238614c2058c15b0092175c26080cf098a1542054c0490c72034c40d831f0aa2057c264400f8072005400780b1015202dc30d40a9824202a42a840b18072005408f816a801f00e400a85d7000e003c06a8465079204844198ea10c363e6c765400f802a00e408f8f3f001e05aa01cc01500721a6420b8181016202e437b91a08173001c0588315002a00e420b81810d323a3c79f8465109e02dc0ef837512a902c600380150072105c1de81810d3202c41678e8f1e7e0a840ef80db10ae105c0c080010812175c24580b881b7105c0c0854f1cfd02c600a80930072105c0c085890b161a6400080350812001c7478f3f06222e1c5cb8b1716a22cdc1198187159a213c05b8ae9213e420c0e44039802a001c0588039062a036c0c08e8f1e7e119405b861481b7001c01c8315016200542ec86170486036c0698279060603c41e482cd07d627c206dc0151d1e3cfc027846481ab176413f831908c900e601c861481a7000420485d70193122c2a84039800e005431c8617218e0c7c0588e8f007206041de80b709ea245c52d891700021024318858911fa05f40ef88d5130a15b474c4039802a185c31c858f0b1600e400a80b11d1e034c1c580c881a70f2416f83ee819339940688ecb03bd02c600a80070c2e02c418a90c7013a16247b5900f0302185400084091d3202dc0dc85912099030e59d8b07000a000401a908b0d721c2c53782a28163005430b858f0b1618e401c8007218e3dac1de809d000210242c486eb201e09cc0df8e988127024c59f814b160d024e0a481551619023e0be8a5b0c660e6a00ac1d101aa005433e8ba280bf0584286808f094d00560f28007042a032400a884f00be024c17c81110316156428581d712cd024e17c811103161574251820322821074372405f8192153c02f409182e605c44ff405f842a017c2ac80070192005442783bd03ca3e14187830703ae060c2298e8f11fa186a02fc00701920ef406a80b9002a03240f2855d0946127c2528215091a001c4278047077a0354101914104b2036c0488147111e017c0498315025213dc27889052082095442d880d035a0e142b4877a8127036c0c181910dca111c2268569089237443098227110e1d8202fc2590122128c252804709ea13cc80584eb0df2024c08b8198802b03242a7800701920ef410a81e501aa017c2ac801501ce02c43f380b30826008403880b901861444820813a8187091437d87a0802b085402f855903ca001c06483bd002a0c3c7c2401589f6035400382f709c2078c7c2830d05d20c1c0c580b9002a142c09d819100f2258a00ac163002a0fba05cc939129e24844a388b51299005614387ad0226030c00a86d10dae2f8460686db0e3606ac05c813717ce345c195822f089a0a7482486e480bf001c02f830f0795017e06a91b101aa079410a805f21fe001c088818b0a3a439c879843100ee01c40a28191064a1ec41a282cd0cc61134277840b14b6010c11480310a32390a02fc2151d1e032400380d503ca08541de83a505ee034c1f6805f0aba123427580c30322197c12e405f874a03540f280c9000e0ef410a80d307da088431e830700bd088600382f70aba1234061874d123a253a061c7ad022600543688be1181a1b240d580c317cd017e0c580070442157402f822d0322198c12ec5c914b508b617482e709e6170c44a859309361d72110c00705ee1eb400a8be1181a06ac5f3855d091a030c7fc811281a7001c06a83bd05ee0fbc19290410aba13bc275819101a60884167874d06821b92110c007077a0fbc1d2822106c208b40c1861b0ad20ac449d897712be1514491422d89863bd2110c2e3063e0d2c6f38e2681a7064424687ad02260df400a86d10dae11145f08c0d0db61d4c0d5813717ce3c14069849b0306211423a84b48193001c06a83c905ca3e1410a81e501aa0f243d985511e9e03246f882208193001c1728f99082e178412e80c884430f2406882b502c5085610a854f1ed508562af80071ed60ef40f280d5074a085417c8699000e078c2b083f30dd6080c0b1890d0d36172210acf6b0abe001c1de81e501aa46c400381e307e6193c13989271cb1080e251849f2282186a02ec05d0e55079600381e5077a05f20f2c1e501aa25a474741e5800e05f41de8f6a83370f741eb89de827b10fc2f041138f5a00540898be0825f0554176411f8a1608b208ac64f021b24cc44c893881ab045413680d50cfe001c1dd83c1082e0b0c77c85511c2e3d3c0868530822b001c1e0841701aa001c1dd83c10c3619fc00385510ee63a3c23e8f8f0aba04360f183ee81ab001c1e08f6a819f199c2a84027876a1782007c9290a61001e06780270c72176400380d50742043489991550b121864344837515324584007410d804e001c06a80cf0302105c31c85d90742) (ReplayFast.packedGroup 6 0x147a38001006a030448b803d1d3d00e61d88a06806f03240028f47000200d42ec85890c360a04057909106ea034c4678147047a00dc3f18eaa806f002c060819505762b32019c5d9001a18e40b586a907423d1c2c4858f007204843558ea10a92021c17b808304ee45ec0ed8261051e0cf474782af006e101c08f8032806f020401b40339682000c01940838016186c057833d1d1e193201cc16b0d5200342b385890b1e0014064803904ee03d4006816b0d5200e400581650c2a090c72b808322f100e62ec86390742002c30d80af21220dd413e90e103be00e42db8769174100e62c48925130600e405340838f621932006c5670016000420480ab0ea205ac06190c701b6033c0718f3f01063a3c06c809d01fa05f40ad8f6d0d5639e4799851305ee0c9408b800d0d2623cc4d38a2b014641fc3318aca801b033c7a38001006a04045a78b95001a2d8a080c751001600042048eaf0ede1cc4514835920fd03f686380f5a3923f4402186151e8e002c0008035122e3b345388e9f177618345df40e38156185407140e791e61a4c47840e382d6030c00580db01ca431c2b3891701c503962eb85d902423a8404c80eb222a131c06640e38016033c7a38001006a00148e48fd100863b3474f810111aa16da06dc2431f95030e0578315024502ae0b58549015502be005861b06ea3f92055c00b0fce186c1ba8a71122e0c547598b20801719a400581d10af2002a049c6dd007a024c59f80c31671029e0008b590b222e8201ec03d046e08ac5b4403d972e08a45bd4037968a2b7c0d08b28801b08bc4b5400b8cd603d406d85890b1e003431c800b064209dc33480ab000210242eb803701c6122a01bc0db0b1e0034005858b06ca416c39482f7048619a40b680ab00021024053845901f200f408980370b5e0b7c00290cf10522174423881d14de29e41038131038a2bc2053c0db0b1e0034005858b06ca416c3348689000210242c686151f061d3c16c86c3219e10cc2298f730215002e06d82430cd205b400084090bae16240539055015e039422c800b007a16cc07e40e581b6090c00084090bae415430a82d6815f036c05390a5001a19a4344824302da02ac14184870c2a3c5c72b80e511dd029e06d82430cd205b400084090c6e16240538ec10a6e0b6405780e701f2002c01e80fd848605b41a882b11e2e0b3442c8823101e36ac180883481cf036c8528669001a034c36186150d12039c22980fd173902be07880ae822711642be900c814f19a406d824302da0034852828301e216bc31c84510d1216242c585370ed608ec42c885d0236029c5d040e58f623e0c3e740db8cd600342ec80e501b6121c14086690c7216240958689119e051c27a83210e9103f60008589159242042f3908281cf16244e88a5d14aa3b3c4ce40e58cd2036c00686890afa154206dc6690a563e0c334866b06ea186c00686890156162c2c685a301b6430c6fd81131211036e7c1814c801b03d4006866a80af0564477400d8cd202ac006805701b6038e3eb803c81b715f405586171e7e3a3c3c888ee80af19a407280ab0b1218547c1815f00ae056448840578002102474c90810b22420a006c6690b16163406d852b0b461b7422c80e502da002c76680ab0b12003401e80490fc21f7c0028a79014e088c581400d8cd2036c2be852b08b2039c2c5858d0b461b741ab80e502da002c76680ab0cb6000420485d90b1204dc13f86170c42057c0cc854f01c60c2402b84790556123407e91f715e62c0c57e8af10c1e3bbc006419981561bb40f5415f8156057a073c637090a121c3f3861681b73e0c2c5858d0cd214ac2d1861501ca02ac0a6879501b6057c07388ec82bf24240acc9350f21053630a80ab000210242c48375121224440f58e98822f045c062857a81a70a0c000858901a5039600084090c6e18c42c48241062603920a3c0010b122afc5ac85e3174104ee3ea8860826f000c59e80dd1565048e2ec8851024504ae00084090b1e09048ac41298876000208fcb4102ae2e7a019cb5900662daa08dc83510460eac43440c98afe0322067c0cf08ae2d3a08bc045007e2b8a06dc631009603141478392815702ac06acf8303a102ae33484f501aa036c0d1914f0155036e08b84650cd23e0c06d41178cd23e0c06a845920ca250429c882e8227039c085c737004a29a206ac0f501a9039e7b9856f14dd03562818f8301ce068c06a846481cf19ac3348f8301ce19a47c1817d0aba157c732858281cf1854055879501ce1b0c2ae40e78bb218c48588863051e3efc15440db8a56035679f90fe81a72ce45a08ab30bce2d42060c0c1169d033e0ac8157167d03265a7814d160d010e0218041161503065658195173d02ae44f909916320634576408fa15a247c559818f163101de1d6854480af019c03084d6804f009c047867f0da6186c047867f024e009e007800700ee04cc2788f35001e1a2403b8617011e3a3c0078007026604ac278904122f20a3427a867f07de015c14c802681530b2409584c8811f003c1a6407b82fa3fb47184077889e3fdc0f640578e5e23747f84039875a0ee44a1401594b6220c2d88884801f074400a86370c72001c01c800f0d32105c0c083bd00ae213c05b8e8f00ee0c5427a884d011d01de31c80771036046a03bc5d906ea29c403b833d051e)))) (q (q (ReplayFast.packedGroup 6 0x2a427b817d0122034c34a8a0500ae3dc452640d3807e29d2054c0a7042602a434a8a528153084c2f2869501521de43598ec30eb61efc78f8695145a1a542f284f70812117c23b847b014617944ed89a905ca0eec0fd832114ce07a430684cc814f185405340c993f60ec4064409b800219fc04d40cf800219fc46c40c9946a28bc31f80ae818b04cc87c88c081870244035c06b127103064ad80bb8dd2255a05cc2e306950036006816281633b242b240999df602640e340af9df6071c0b9894a814f021433487a30cd2029c52887930c9a02bc0b980a7145601be22f85570aaa150c51b8a450ef21ddc2fc84ad0ebe1c9c0378491092629b420d89c10b561ec4732820513da0ccc50440af94ee029e2d2869f014d02ae0b9908d20c2150c22f8a7c815305cc84690610a86117c54085531509029e32685570aaa1e4c0b985e50e12290c51a834f09b612b43bc86b30fba1ab4704875f0f7e275c4d284931f9e3ce44df8a650f621afc4f58143032a04c467940a59a46349c23a8be6813b05cc332409982e625d2049c5fd074d023e0008165061618f2043c0010d023cd478040838b8e0ce203fce65117d01ee00080eb0535002e0058e65059e461c3a2405f8cbe064202bc3b11409013e1a291e307e90116000898c807f139c01f84ab0fce134201fc60d09ce112c3f38182807b0acc4cc403ba1f200341bd400b842607fc87c800d001500de4b784ad12c900d61db896c80670f844d74015800a19b2006c141234e050a005c37b04250016000811080070c8c18e4001800a000c1048000800b15d4001c00100c200640018181000a13d401940058002002c001800d0d12003c0024003801a01ec00080190006428400680010016003c3c7808e800b0574005804d009216242c587d90fca1f7c3f085b10869000e006800b00020014007801509ea000c01e40158016013402485890b1605740e18879002a10d2006c54b001900ce6ff85f0801b00042b885730c2a0034023804900161e3c0ef8804801b0574005804d009216242c5887b112622747f0843480030004344803300764294006800b000e013c01a8fd3000200dc07b8af68077013c0198035001a3f4c000863901ee0c7201bc00b008900d60008689007600cc02780a5022e00d400684f5000200dc01f836309ea029408b803f0b12163c13b800b0b161abc48b8a5b123229c47c980b11472230c8e48211040e234a01dc04f0066002c01a800d000218e4003803b06360d8c0c085510152105a01dc0010d1200de01980352122013c07c8001001a00dc01a9091009e0034000803b0505013e0008689001a002c30a8416806b0004344800d00660004001800b0c7200d418e907715ee011646388cd0d42232a01ac033009e00d2021c0f9008500de121800b0c723f048c887b11ed500d60008689001a00cc0008003000b002c30a86af0b6e24248418b508007002c31c85890b1e001c0d182770641000600681d10066431c006800b001e000401a84090b12162c00280db006e13d405280cf022e245c52d89131d32000c2b68bbf16c621042ed403f819e002c000803508121624357891714b6244c74c80030ada2efc2ed8b62806f002c019800501b6431c006800f000218542db8b51177a2d945cb908302aa08bc0224005801a00cc005800f007e001479f80371d1e03e405290c70c72015c18f855f0ac212fc0b5852d21c60b1411d834901260f7c553870280af00cc027c0f902d6010e22c856a806f3a3c0058698800b0014019803f009e03e4006800b0bae18dc31c863102d6153c37091b90912142c02f4005806600fc027800d0016003c00084090086001405c80010812176431c83cd13e2206c01b877e800b00fc019800d0016003c021804f0002102405c8033218e0034005800f00860b0c220803f009e46741648261014a1b7408b8001006a05ac214814502c205b40028463017601fc35b404380161abc7a5403f801a002c0078033000218542db803f16a22ef456690830ea211d447c403f800216f418190c7001616dc3ca8b0316a22ef459b8b6515d22e5c10d803f045e0492019c04300ae00340198688808b1f6c44840338016003c30b85b7006607445a840338016185c2db8b87047a020c27a80a5177e04a45dc81570ada011401940838016185c2db83752106242203dc00b11e623c435088e880af010c344800d02d6185c005800f00ad010e006803d8016185c20b400d8ae615c400640378486002c31b86390c623eec7d884888067000401a80031d5500362a58575006e00cc00685670c7205ac08286ab1d4200f4021807b067a02bc1b1831a808704140ad81211e8e000401a85d70bb218e41d08099010603141b19167225e13ec08b809716822e7c5ac811f16d6000c11286bc807b00dc006803302d63a8419286ab05ee056c7a38567001623dc141909101ca05f47b687b309f6027407380cf01821c9428f86630ede1cc41ac403780661d440068567001600040b58037007a0d8c04386150b6e010c5de8acd16ca099423a88b8810f00dc1b180c90182000430a80d3008606545648acd156a08c40ea40438ea2002c00084090b12162c3c180a7174216d4544403d806e03240028f470016000401a85d90c72162c2c782832122387c02180870c2a245c01e85b71d3e2efa043c0430192) (q (ReplayFast.packedGroup 6 0x1ef452e4075876e23cc1db805d0756235a037c24d05863e4c7ed82ac80d7036c336405d876e231202dd1d90ab901561d286890e3900c60bb84db05c20f4c0ee8685027d00ae2a58005805622b4015894f0cfa00a408680050a9e03dc018855900ba133c4a48955129a24e44a3806b0bf22cc4100901f124100c64ad894d1272074c499402b8cfa00a408681d10a9e03dc01580310ab20fcc02a81bf012234840ef886680ab0fcc0e8862d081e34844d08a5f1492288c4f38f671cc500c601580290ac2070c01881a31b360c1c3444031800a153c267802b03a203dc0df84530122349a015c67d00521b5406c40298d12140c00388e901ee00142a788ef00aa00a42ac83e6805307442678074800b153c07b84e10cfa00142b081c30d123a3c0e8806f078600a406d8d9b000e00ac08f86168057153c0e186891d1e00a43d888bf0cfa13841a18325074a00ac27d805b0806100428a84f50061016e2a7868911d213841e1847100b6186c84482c9068e01d638280be80b7153c33e807901ca016c03a8722806300c445688e311ce038446b40298052181423881c107dd01be0b583071b35001607b867d0ab20014026806f085610b42848513015205ac0038203057e07440fd420381ee001433e806f085a128401f804d040502a627085970152366a101c67d021a0bbc0ea8296800b138433e803b0ab200140b5800711d207fe0fb88f483f719f41f9800102c505ae36a814783a2009a002c4e10cfa14ac28a80051b3503a607490a281ef1a2407b81c3070e3a3a07bc67d0ac207ec17982f10d120e341df838703fe051c07b810308dd051e1c682f10d32051c282816a83ff0a44237803e83f719f406c41f78d3623c20d1c007203e07b4319817d03a2003c013854f1136347c4d081a3133a288c03b8a48834726844ce8a231492068c52c41ed9422001a0f5c52b0049055e0ab81e989d63e3202fc05f0ab9042624f810883cb195c459419d8b0a06720e9c3d50ca6074c359915d0ba6172c39f823883c715d40e441e19042077e1f083d31415077632c888083b7026c301412599f204920a1c0cf0285070e2708104836f1ee41cf41498762171c124862307061acc3d2410f8286043c0e140e188c2181c05e8eb904960f5c0bb8423083e1cec39e854701c21c543af86ef09be0a5424a8493036e089c21e81490415075e197862f0c2d07561298746813b240c46f809d142d07262b8800a838f07741a541c58756273a0e1cea1208e0c72075c6c701d6126474a41b9817a1c543af84930c260a4a015c02b239d068e30580d2833303dc1fb400b8a9615cc0054183826227b20c0c17302ea250a000c0010405008e0008022824f0004093413d800204f2016c001005900ae000802a804f0004013416b800207820b0c001054d057e00088aa82bb0004365415b80023afa0acc0012069055e00091fc82ab0004299414f800211fa0a6c001207d051e000852881ff000407f413780021842095c00110d504a6000883c824b0004873412380024602090c00109b9047e0008ef8822f0004436411580022572089c00105f10446000913e821b00040f1410b80020962084c00103ad04160008e0680a30004028410180023caa07ec001066103e6000919681ef000473740958002025207ac001238d03ae0008f8e81cf000470b40e580023c0206dc001101103660008f84819f000481640c9800240aa062c001208102ae00090248153000431a40a7800232ba04dc001021101be000850e80bf0004715405780023862022c00103d900fe00085e08077000431e403787ba27ba005c54900163e0c30a87a311dd00d60008774801702a42aa8001014e13bc27b80a90aae0ffc01a800b02fa00ec82083c7076e04cc22580c5015e00dc3b18d47091e28da01dc00b02fa00d40548557014e13dc01d80af02660e941e480ab0d8e25f449b894312e6043445e403b814e02a401a800b1f06017c0be867f007e011401d8a728017000405384ef0eea000401a80a709de13dc054800b015e3a3c79a80d88017002c02b805f8f26262202bc21314ee1c24528817300dd002e02b84f70582002c4ac405789de033c7474035800202a42ab80a709de13dc04d817d00be41041e38133089602bc01a80570e1212b40644035800241041e383b7026643e40a7893d0cfe18f43d883250d16159c32d82c10a4a00544048367066e1dbc0b180351cae1d0c14483e480bf029c054809b02fa155c27b805f015e04cc1e480ab0d8e0fbc08a40af800219fc01591ce8157000433f83c90c361b1c7148ef907de3b8c0a1816280bf026c7c1805f0f26015a02fc0570d3e293c50389eb14860ec41e988bc80af015c538863f149a02bc513403f89ee00fc02f8a70801b43e4006409b814e02a406d80ab09de13dc04d80e31d1e036600080d881c7000479a40ab8aae1024055879312a902ae109869f0e1228d41b98a4f0eb239b405540db8002029c05484ef09ee0b043ba8f350b32000479a867f1d1e460406cc0cf06aa04ca069c175054902a605480c1015202c40694037806e2622069c95b12aa1a544ac40a98c2a02a2058c503016102a605380a901a61d8c5158a5114f6282422f848303ee19342a189d91ece3e344f640d3800213bc1098a2b14a229ec0b9845f0a8617dc35987c90eea37cc4f640a9814e) (ReplayFast.packedGroup 6 0x42c420c800280cf351408980671a42058c0ca90b117e1019e08c805905090196270806502f9005e28184e111d2005c032c0e3000d005e28188e90cfe005c0868006802f1bd403c400389c23d3473580650aa2000c29681a909e640dc033801708d5000e27c81f5082a000a032c0650f7501e64a788e900f226ec73287b10106280203cc9bb00f2399405f407989f601e2041c3b102e2292404189e6822f3c3c6cf410591fe23ba025c3e900964112081d1bd11a103d607a81e30dd903d608180f511e1040e0f186d881ef00ac270812881eb03d40f188e881eb159c07a8689126a19a207ac5670f2103b613c80e19e5a057a06dc3d708c205dc36f86290c3e189431586c081af1604005409387d2024c01a40cf83c6001a052c15b014a186a05fc17d000900666558018817315742708d9b01b60fba058c3a91e0d02b6690818d194102060408ebb12b50296076812081333d840898e2e805b00b48c340438cd219ac30a80430c2d006600c81e4812b00640ea40438032010a049c01901ad01f600c836a80db0064162406980321302001c0190005019e00c846880cb006486f40638032165a030c0190995013600c859280970064290404980320da2023c01905a5011600c807c803f007c33f86151d1e0e2423e803e803f0064172867f0c2e007c08284b909d2011200fc2e523761ecc023854900223d3c10f801e808f006417291bb0f6600b48c3919322f20c6c11f84c90c2900b633f8095022d007e33f832f0aba195c2028154803b006426d85670cea1a0c17b86470d4625544a380d11d4a3bec2cb87770f5625443d981f31265006e846854308be288200cc7f700d2018c030801b0032011c024806500ce02640e7801d003e03d401684d5092e015c0bd82d102760912016c78f003a007c07a806500d2018401682d100c602640e7804700920dec430402d803a02640348f6f03bd007e04c801e803b026400e801f838601a4430401d803e006c00c817900c6018404c81cf009201a400e806500ce19fc148821103be153c05684d700da333c01682d705aa407c3d882f503a6029c052402d80c6018404c81cf0422006c00c8179008e01a402481df00da312400f82910aba019c2a784d703560134025824506f608740ee401f8fae0264007801b003205e40318061039e01a403380b90a7a007c39786890381007e05c806300c202640e78047003602c433f8069003e019403390930e8241940168092817301a400d801902f2026400281de816302640348698813307342a580690132152c0e6880a8133080c4524093a356082a036c7d702e605c441b406980c210e43c780cf0fae018c0308019008e0124032806700d2024c4038163013202b443a80bf1032028c43f817300d90266067809301321524446409380d20264049882d019e081c34980b11061024e103868303f6152410380690fee011c0248163079e006403080ad017e024c34980cf017221cc297813f0ac9024e1038693012502fe067820107ed024e3eb804d102e204c2d3852f02e6205404988108173081c06787d70092028c07b884b026205cc5ef4099819e0384103406980d2033c0b5820680d301a417587d700c6018400d80b9025a02641d0867b0265026603480bf079e1f5c05c91ab019e081c1d28103104a191c148855f10fe152404c88748207217410386830fae16fc3e386b103f615244118dd7107d01a6103868300d2046c1098102823701a406782070d06011c024816307ea08041e44069819e081c0348103023620e4349883a82371f5c02380490762069a081c0cf040e018c030806500ce08144034069a35602e43eb8063003604b400c81332142112c033806100ca1d0410090930a9219dc0678207008e20d41d888c100d2201c40087ef05721fb2034c7d7008e0124034893f091e21da067c2070d061f5c0318061023a1fdc0e780270f1e033c08180b9042220d41e3811b2381033e08e87f70422018c03081cf2356052406781aa84231f5c0df885282931fdc08e80630fae01840e782070d060124747804707d6080404b83c9127e214a067c0cf10b904768d582070d061f5c026801b003215542ab817b0422073440087fd0ff61fcc3ff8421076205d46a381490fd617441008803023a084e05c83c6839b155c2aa91ab039908462ab85552356040c07a81cd023b1fc440087fd0ff61fb408e87fe839b018403181cd0417006400d817b00d221744238421108506ae0258047009206aa103c8690a96214c3eb801b040e00640bc806100c607343fb8069009a169c02581bf10ba024468c859f1a55081e508878f040e018c03081cd008e0124163420780c60194103868907160e1c105836f0cfa19b4275803a8417152c3d98209800a157a103c7d70a96001a102c6931005080e345880b10c106ae6728c5b03563462100c24d0586394a0fdc8690d2e214a07ac3eb01e90776145881e8383070432081dc83bf1e6c43041dd911621f428d88a683a728843fc81311055070e438869d10a5070644480131145040e1f480be81eb040c07a40f78d0605ac423852f01ee214a0b5c8710d26219205cc04b009202e209fce75107d047e12385b881ef21a4070c69710e1033e4148207103902fe1758c6481730d9405c4069809a011c024806881530cf40678f18807323c401c8a7680f3))) (q (q (ReplayFast.packedGroup 6 0x17e304864d00be155420b405f8c12105c32685570c1229143268e8f079e02b43c98a770cf2192c51b8461015e3ac43cc87790eee1d9c06089c10f62017c4f685010cba0292060c24b037102be304864d015a3a3c1f48609082e19340578557146d02be3c980af138227b41ee8a4509b6017c05e846101771e240b987a2815f1824732864c815b18243868a50814b0b841e984db0b9e1e6426d91948147293c50380db14690186283814c80b30c1c01d404b8096154201bc3e3006d00ce01989c2808b18545088059008a078c7b5405f8306291202cc01f0d1201642a84045808a0db42088f40808b017c33782e50d02036403080a3008a12fc2ae40a38986157202fc2e50d021164051831d064205b4120804500c2130c02f40a385ca1a04028407391ea033446840699ce61b9c2d6405b802e016c4ab80bb0d36043a02dc01700d2252c270852f129e1a5c02d406989f6005c345806912b2152c2af4069802e1a5c07f405b92b21a2400ec12b0055005e0f180a312aa005c06885510a06016a00bc94f12b6028c4aa867f0d1222b40e88e8f014a3cfc01380a312aa256c2a780af128e22b4341867f002e253432d826b00c619b4353895312a200ac3e685ed12961b2426d81d9017e06442b4856d1c1243f460640178146255400b91f30039005e00b854b115a1a2429c800e803b01a400e894880d3028c4aa80170a96253c4568069129614ac4ab8073046901a600b854f128e028c4aa854b129e253427d81d90a7a09ac4a9401d802e153c4a380a312aa22b434483a5129a02b44a58ea50ef21c4400e80690c362484158806d04d2091c495401d815a252c254801c815b005c2a5894f0a561564127401d802e153c4a380a312aa22b44a684db095e02b44904017814625544a689590182253c06886970a6e14ac4ad894b0aba043426184bb003a19ac00b892e821b028c30a89548183145c29385351296255c0608549021a251a034c0690c350436325894d09b63a943bb876709fe04342ab89488147078c3e980a30a96153c4a3802b129e22b44a6894b09b63a94328877d12423a2434e895b1ede3a3c80f893900f20f3c058892e814704444ad894d0226252c26d817d02de22b43048f6f1cca24842a7892b06820b3c2f4894722d217ec123845f01462ae4106411382fa1384094868882231a74087c54b129d043620d84210b4e254a07fc1e3129d03e634086891d1e0e2401f40e98cfe00fa06fc1e3004d03760f08932819b0f5446b40bf89e2023a056c0690c2d02861e4801f0799012e47380ad009602fc00f80dd0a9223a435188ee809722dc06e854911d2035c06e88c50a9223a402582db019a0fc4050404b817e153c1e680ad11a2012c01a40dd8a9e23ca05fc54f017e23ca06bc6a111e102b605688f4819b23ac351806311dd02fe45b88d7015a3b6c05f8645075e083c3da8e6d1bde072c45640bf922a236c4568f811bed02b62a788f30a921a5c474409f836a414204ec0ff059d021e4a689e5026228ea002c40f0009020e33e867f0e6d01ee2aa80be80f3030c38240738aaa051a033c16702c101960f1855080b315f406b40418a6e14e4022402f813a010401740298aaa19fc07c802880a70cd433640418d2a1c3a017c763030225f200bc16d00fa14f2006ce0f0cd900160e88053000a253c00b88e9005e044c327806701920032017c8e9129e34840dd81bd0cb6005c0b18cd901922fc4327802f032a3514039827100b2010408484f5101a11240d64059846608bc11489011a5a07f469740418082390c098852309ea06b2029c94f002e23a402c81d10c9e3a840418053015a01946b9807382ca0c540724065929e005c0e888e900b2193c7508163015a300c03d8d81000a196c041805300ca00bc676804100e605c40a5809f1aae08bc043876d00f2392424e80cd050e3c42066cced129e058c06684a51b0613d417d81ac80f3253c0b181110f5e0a7c03c407b81ba037c6b28d851d96127c03d409f99da052c601802f11d2193c27a81ad01d2043406e809f1aca07f413a82bd132104366c080411d3d03a611982291aca07f46ad4065980600bc6768041129e058c474864f002e18ec032830f028a059408482710e3e20340d684490a4a1db406f87b7010e08cc44b8d64815b067c0c38be4810f33b47ff8d568107063c0c48c0280e7253c0e888e900b2193c03880730c76021c316407383a223a402c864f1d4201cc4f386330746095c327825b073a08643f482bd04e101e615e89de80cb0c3c072405983a2253c00b80c900b223a40b18067001b01940a0896d001a01c47a7813680b33a8402c8162800b253c4748007001e0014552810f00f205c450789df026234340c7818d03122f94641805919d901e6474800f129e005c6a2807901922fc40ca81971a4203a4648407991d2003c0038005021e253c0e88162802f1a0400b400591d2000c0e8800480cb0194474800303a200144a781630a1601e45a3801480f3253c4748079030a0684619407991d2253c0e88003000a058c2858b2b0029019e056818903263242002ca5b004e001454d4065929e000c52f83e307b60f844dd8a011f36279a00bc62d1655000e474867f129e01e414385030346138400b8065000e003c08680e301b20b9c174819b0c5a35143d480671922065c0c98bf1015a) (ReplayFast.packedGroup 6 0x17401181330786399400040238cfa026c01140018072011c00181e300560744021801900021b92011c67d004500e602381e3041200e400c804303c60b3c001802b03a219f473283c303b62722023c05d02fa041c00c804303c60174015817d000e3994167800303a219f40ed825f000300044d6400383c60744043801900061d941e1817d00f2347a001c1e30006157c747804700320fa42cc80b31e9e03e2001c0030d110176021800100ba275434e809e808f00e46cd803903c6010c2af80470cd9013633e80f101da1a22021c0430cb601a2021c02b03c6028c02680430a06078c036855c809b01c40218689077a078c0268e8f02ae0fbc001806b0ab9013602181e30ac201342618614809b01b4052403b809a00ea036c65700fa19aa035c65700da185a034c02b03c6028a021c0010086275a029c1e9029901263d880688057000401588e5118a138436a80ba807f14ac7c6402b80563e040f18001118a00ac50888e911ea01cc2e081f6806f17d408f402b91ce00ac00088c5142201e2015c02b09b615043be8e890032235c45b82491e460e02015c00114222312011c11701c9006600c81e30056157a00cc0b5203e006401f804900461e7c05a901f006e078c015855d092e3d3c3d88f6f02fa19f40ed911b0cda0c5c2cc81228093407c04f40238056078c011855c808f009405e4023816a407c00c8023007f07ac05e40238cfa02d480f8f6f1d1e0fbc029802303b61a2488d866d00d605a419d84e509c6011c04a803f0216079c24b827504f603ec0244053814e13cc029404987de19ac3a78048803300ac0f180b51d1e3dbc16f855d00320fba05ac0b9006d00ae05a802a817b00044ea4037a03e00da05dc67d007502e680f80ce816b3dbc0be40a583c6158204fc1e30002274201bc001118900ce01b8032810f078c000870280f7078443380dc80bb00044ed40398002078c00388c4802700e400983d10d2e01741d289ef00b60b847ac8a5280bb004c1e88379050e0fe434b868300b6159c3a581d123be35e201cc37900260a1c4de401380721a8c00989d505ba0eac526813512a9004e01c85c1002500e6350824b06f21a0c03d8e8f00b60f3c02e8a4f00723bc202ec07b1d1e0f3c02d824b050e018c034805d139e0714525864705ba17ac8ed405d86f21a0c77883ab00b901a6747867f018a0b8c1b28f8d067e02a4276806880f71a5c2b3824b050e0de43418f6b00b602045298ef10b821dc2034c1c7063d00f62c38654805307bc2f786490e761ce438887211c8a099c17f830502a238ca00ec2dd07b60dfa000c68903c60004001855e8037078c00bc1010abd000e270801c80030004473802900f2000c39e86b3211a4184472855911c5000e000802900f23a3c1e788d705ba3e1a000ce8f0052078c061817d000219f488d868b002e000c0df801b00f604942ae8a3b199e021c05c8a4d004a3e7a00dc02902fa00ac1e78029018600043458017000606fc01e83a9003500f60be911b0cfa049466781e30aba0f3c345801713fa153c09889f913ba117c05c809f140a02d401284b30f42126c782401b85ba0dfc39e854f0d66006a001c02905ee078c5008003147a29240a982dd1d1e0f3c1bb400180020bdc052402983c6000417b80290086001c47840298d16078c00b802911de29645268f6f13460ecc03480318a9e289a014c68b03c6005c000867d0052296c4748003147a29247b78e6502e6049474787b3133a1dec16789e7076604c467f8f3f19a500a600480290d16005c33e8f6f1cca0b3c01881bf11c604142ac856d004a04943d988e51a0a04c446840319cca3dbc3458017000200a401880bb020a242c0b985591d1e1ecc01e83cf211a1df437881b30262153c4c789e3076601a205dcf6f0d16005c0008029006202ec2ac88e3132e0ecc034854f143d02ee0f18f6f1cca0b3c0e880250aba228424b80f88063078c0e8868b002e19f45178a4f148e15647b78e65024a1ecc1678f5d010e339a014c1e303a21a2c00b84b10052291c7b78e65059e26e47ae80bd1ad63b2c62e402981ea1184258868b002e05cc2a18e651ede1de43af849313160ecc034854f136500060f18001018223a2000c65b0012033406080bb0cb60bdc01488e70062261c17b80bb01a200a434480cd0182196c00080318f661ec447288bf0c9600c446b40018cfa078c2ae800106e2078c0e8867d1d1e04540a180f280531a2407b802881a3030447740cd81761a2c00b40c183c6030205dc1e30176030632d82f7000d02ee32d81fe815302a4092869102b102e634485670cfa1ec40ab83c3003202e2057c0d90abd02b602d81bf149100c632182dd0789002601880090d4a017e0f181a311d100260188009015a2692004c05b00be00c447880af0bf2293c230817320c200240f68a06815f23c452780af1ce6393472d40af8a9a28a2056d01f014b033c478405f806228d402f855711e2028e007868880bf18240f1869880631824326841700be1a7c0188557146900c630484170c9a155402d805f0c121c3402f869f1486028c4f581310062182432684db08c23a3c1e783eb137e02f405d40a3806218243d9864c8063017c2f2869f0c12105c32680310f62155c4df80a30f2500c602f869f140e18244f580a514861e4c018870c814b182420b85550c99)) (q (ReplayFast.packedGroup 6 0x763d980048027078c009401789ea005a00cc2eb05c6001a00bc02f09e200d2007c06900c1002e00b800b003a05f2005d11b001e14d4005400f801e001c080802c801f005c227800f0032007400f8084803305f400bc1e3002e003c7d180070092004a00bc017001e006412881b68033003c00b800700460fd404c81e30031008e340867f01020fd403c8b2a802f005c01181e30105008e0078f9b000e005c004801f9ec2027400f4017801e005c03783ed0149005e00b800f00ca00cc7cd800705c60bdc126828704c2016c1928023055a478c19d8f5100da03cc122823301220adc38c872d1c2204bc0dd8b1b00a1005e00780651f36005c0118fda802f00cc1ae80168047031c88c80ac801f008c0f1800e804700ac0f18037000e3e340128022806f078c015802da1fe0fa42af402b807e0404003401f9f1a020c0334013801202e2008c0a10061000602381e311d21a5c00981e3012e140c0f188e50022238400081e31e9e015a008c8f511ce007c4628647002223b401e8efb05b60e940818138803f23d407a801f11c2038c26c801111da239c01688b70a7e1de401b807e802303d447a81e30022007c018401191ea078c46286470056025c47280f511ce1ecc031801111a223ac47082db033900ae281802a809f0e5434080d9014e157200bc033002e013a021c08f0cd900be7c68006803b0074067802b83c6025a00ec3bb00120112003c17d0056446c03a801300b6015468f8b4302e2078c00e800702661aac27a80a30212370a003c05b0026446c03a80551a3e05c40f1801d000e2d0c0178043014635e40548217024e370a02ac1e300a900be0648fdb2162438433f8b27093e00bc056404380b6347c5a181af0192318200ec01d00850156009805b037e016400eca010026001c00e807d00b6004c0b8805500c63a3c1e789d101623a243e0843714a901f602d801302e2007402a8e8f079e27442f286471d0602c200eca01002601544e88a5f00b605c432383db0d2a007439d8e890e2a1f043e585bf013e1a3432989e714ae16a405a807c813f1a3c2e28686810b027c042406f80de021205cc1470109008e0118084802b0054042408b81160212022c045010902de06f808481071824041402f8c1200ba00fc01f010902d60eb8084815b1b1c04240a1827a0212013c02701090046008808480ef185c04240659f260212031c063010901763398084809f3a54042404d85960212019c2c3010900a616480848033028403b4017809e0fca001c0031d1e016c01980811d1e005a001c0191d1e000a00cc0191d1e19cc014807b04ae00ee03280e70ac100a6747867301d626a4304828700b6196c192806314ce02b4505824900c2276c16e80290f0e23d200cc68b00b60f6c1f183e1003200ec500807d00ba279c34080b480771a2c00240198d2e1a6c00c805b07b61d5434b83e107c61a2c01d807d00ba013405ac0eb015b44dc2e0803880c338bc7c680610249029e01880a702f90096012805e814f0e5c07340a38e2e209c0d240a1828e025e04b88e880db0b8c0f88f5103e201b204ecf8d0a760572009c1e311d2011c07a88ef01ae235c04e88bf1f0623a40098046813f00fc011409d85be011c0318f8311d2235c34b88f511d622dc3d8864511a23a14456409b9af231e42ff81a11cf2351204bc0d7008d02568258030809706641f940018002012a045c001014100be000802e80eb000403a408780021d2203ec0010fa101de000841680e7000404b406d80021752035c00113e10196000806480d300044b4405f80021f3a02ec00101950166000878a80a700041e4404d800227b2023c00111e5010e0008a1880770004504403980020f32018c0010aa100ae00083c680473e3401181f9008232ac024855a80473e341b282e3063e19cc0334019800229da00ac61b01161e02002c0011ed5000e39b80018002284488d817d0d12000c00a805f0086006433e80051d1e02740118668800b078c000867d00a60fcc002401583c600ac007801503c6082200ac0150032010c001802b0cfa0134747809d004619c418b402383c6000433e852b0aba13ac01d401580020c5400a81e3001e00aa00ac4f50cd9000e0188003000200ac00c8009002a008c01c81eb0cda011c18a86e510de02dc0c288a0808f00ac33e80bf0b7500e60158d1b037e016a011c031002a1a74001802b0032294c505817500450056001802b0032078c4ce8a01149201dc00a40318006010c015801903c61c3c52c80239a3615bc2b68d391a7602dc27a83fc80070064001802b016e008c01c861303c600c403c89a11a4d00e6309802b03c601e40568d26806300ac00c80b702ea0f62011c0190056010c0f18a051346293452c88b50061000e0f180190056000c02d81bf133a010c52c89a1015a182c06980158a9e288a001c1e3005601e40008be70d12000c1318d1706320c4c643818b02a208cc007805b074a000417b80430d06196c6cd835f0e661e5c00a8a4d140a1a9c52083db02fd00566cd81e30abe078c49a866c80071a2400c81e300f2008c3098d27133a000c00083a5005600640f1867d0d3a016c4c9899b135224d4084866d00b200547c68c49062a13645f0898f03621732011c0430032268a001c043003200244d1400183c600ac00380470006078c01581d10032) (ReplayFast.packedGroup 4 0x1000a446c00181e3000e013c7474003800600160be80068007000c0038395089e003a001c00703c60024002800309ea0032001c1e3000e113c001838f015d000e0f18009000a001c227800304a200ea001c007089e016c0058087000613f404480c91bfe01c404d4009800e00240228391089e078c01d400783c607440048027002200240038029009a010433440118012009c02e801300120042003c007002600e4029806b0d020b940f180d9006200240058f4f0116012a003c017002a004c00c9105011a03a400580211e7a438402d80071ed201cc025807b06b50066870805b0026001c7b480170016072403980a3042e10c404a4007800e004c00d801d21c21a0402d808701560064051401d8d0203bc070401b802e005688d81328027005c00485dd0036007400980150265004e00e85dd0012005400d8013002e07241d2801d00a60e24001864e803b002400e826d00ed0076004801b002e04cc1378076803703540094015829e005200bc1e309e200240e880b70012017427a80428013078c00b80088033002c059807101f9005e02f81eb0cd1002e009801700163d8400387b30035003e0f180ae8017078c0058053003a014c3408039001e1a0400c80d90126157a00bc0170025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27182 : (runProg 6 (evenMask 217) (s27182,get4 s27182 0) p27182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h110 h111 h116 h118 h119 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27182 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4104 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z914,(R (R Z5514 u32 32) u96 96),Z914,Z914⟩,⟨(R u65 Z1692 65),Z6783,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u1 Z176 1),Z4650,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1126 u118 118),Z5662,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u110 Z1959 110),Z7042,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4876 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,Z6150,Z1310,Z1310⟩,⟨(R Z2212 u47 47),Z7229,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3495⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5038 u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1471,Z6462,Z1471,Z1471⟩,⟨(R u110 Z2495 110),Z7453,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4262 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5589 u32 32) u96 96),Z969,Z969⟩,⟨Z1782,Z6839,Z1782,Z1782⟩,(R u57 Z2917 57)⟩,⟨⟨Z243,Z4699,Z243,Z243⟩,⟨Z1163,Z5854,Z1163,Z1163⟩,⟨(R u111 Z2014 111),Z7073,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1339 u122 122),Z6246,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2266 u42 42),Z7298,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3566⟩,⟨⟨Z707,(R (R Z5122 u32 32) u96 96),Z707,Z707⟩,⟨Z1498,(R Z6562 u116 116),Z1498,Z1498⟩,⟨Z2634,Z7567,Z2634,Z2634⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4426 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5621 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6909,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2948 57)⟩,⟨⟨Z303,(R Z4780 u78 78),Z303,Z303⟩,⟨Z1211,Z5992,Z1211,Z1211⟩,⟨Z2064,(R Z7126 u116 116),Z2064,Z2064⟩,Z3359⟩,⟨⟨(R Z544 u79 79),(R Z4976 u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1378,Z6310,Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u47 47),Z7344,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3606⟩,⟨⟨Z771,(R (R Z5245 u32 32) u96 96),Z771,Z771⟩,⟨Z1544,Z6715,Z1544,Z1544⟩,⟨Z2691,Z7718,Z2691,Z2691⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4456 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z5638 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z6936,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z6070,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7183,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3427⟩,⟨⟨(R u68 Z581 68),(R Z4998 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1422,Z6378,Z1422,Z1422⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z7423,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),Z5429,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1572,Z6749,Z1572,Z1572⟩,(R (R (R u117 Z2752 117) u118 118) u119 119),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4120 u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5519 u32 32) u96 96),Z938,Z938⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,Z2859⟩,⟨⟨(R u65 Z206 65),Z4660,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5694,Z1134,Z1134⟩,⟨(R u110 Z1968 110),Z7055,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R (R (R Z3206 u118 118) u122 122) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4885 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,Z6178,Z1316,Z1316⟩,⟨(R u111 Z2220 111),Z7238,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3503⟩,⟨⟨Z655,(R Z5052 u79 79),Z655,Z655⟩,⟨Z1475,Z6494,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7459 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4320 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z5595 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,Z6884,Z1790,Z1790⟩,(R u57 Z2926 57)⟩,⟨⟨Z264,(R (R Z4736 u78 78) u79 79),Z264,Z264⟩,⟨(R Z1177 u119 119),Z5872,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2030,(R Z7080 u116 116),Z2030,Z2030⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u106 Z476 106),(R Z4920 u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1347,Z6258,Z1347,Z1347⟩,⟨(R u106 Z2270 106),Z7302,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3577⟩,⟨⟨Z713,(R (R Z5126 u32 32) u96 96),Z713,Z713⟩,⟨Z1506,Z6582,Z1506,Z1506⟩,⟨(R (R (R Z2661 u116 116) u119 119) u123 123),Z7579,(R (R (R Z2661 u116 116) u119 119) u123 123),(R (R (R Z2661 u116 116) u119 119) u123 123)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z6917,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z328 u79 79),(R Z4794 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1221,Z6006,Z1221,Z1221⟩,⟨Z2072,(R Z7135 u116 116),Z2072,Z2072⟩,Z3382⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1390 u123 123),Z6318,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z7356,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,Z3633⟩,⟨⟨(R Z783 u32 32),Z5322,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6732,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2725 53),(R Z7806 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4464 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,(R (R Z5643 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z6940,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z6094 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z7191,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3456⟩,⟨⟨(R u68 Z589 68),(R Z5005 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1430,Z6406,Z1430,Z1430⟩,⟨(R u64 Z2471 64),Z7427,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3725⟩,⟨⟨Z864,(R (R Z5439 u32 32) u96 96),Z864,Z864⟩,⟨Z1592,Z6766,Z1592,Z1592⟩,(R u53 Z2757 53),(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4156,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z5555,Z948,Z948⟩,⟨(R Z1736 u42 42),Z6813,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2878⟩,⟨⟨(R u65 Z213 65),Z4676,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,Z5802,Z1151,Z1151⟩,⟨(R Z1998 u47 47),Z7059,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4890 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z6206,Z1322,Z1322⟩,⟨(R u111 Z2228 111),Z7260,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3531⟩,⟨⟨Z663,Z5095,Z663,Z663⟩,⟨Z1481,Z6510,Z1481,Z1481⟩,⟨Z2576,Z7492,Z2576,Z2576⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4360,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5601 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,Z6891,Z1813,Z1813⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z279 u78 78),(R (R Z4745 u78 78) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1182,Z5966,Z1182,Z1182⟩,⟨Z2038,Z7107,Z2038,Z2038⟩,Z3331⟩,⟨⟨Z512,(R Z4948 u79 79),Z512,Z512⟩,⟨Z1365,Z6269,Z1365,Z1365⟩,⟨Z2276,Z7327,Z2276,Z2276⟩,Z3586⟩,⟨⟨Z722,(R (R Z5222 u32 32) u96 96),Z722,Z722⟩,⟨Z1510,Z6610,Z1510,Z1510⟩,⟨Z2668,Z7597,Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4443 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z6923,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3011 57)⟩,⟨⟨Z334,(R (R (R Z4800 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1231,Z6034,Z1231,Z1231⟩,⟨Z2078,Z7175,Z2078,Z2078⟩,Z3412⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R Z6342 u116 116),Z1394,Z1394⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z7365,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,Z3644⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5345 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1564,Z6737,Z1564,Z1564⟩,(R u53 Z2732 53),(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4468 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,(R (R Z5647 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1919 u109 109),Z6972,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z6118,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z7195,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3467⟩,⟨⟨Z602,(R Z5023 u79 79),Z602,Z602⟩,⟨(R Z1442 u96 96),Z6416,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u111 (R u110 Z2481 110) 111),Z7434,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,Z3732⟩,⟨⟨Z885,Z5478,Z885,Z885⟩,⟨(R Z1601 u96 96),Z6770,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2761 53),(R Z4064 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,Z5570,Z964,Z964⟩,⟨Z1761,(R Z6827 u116 116),Z1761,Z1761⟩,(R (R (R Z2908 u116 116) u118 118) u119 119)⟩,⟨⟨Z225,Z4690,Z225,Z225⟩,⟨Z1157,Z5847,Z1157,Z1157⟩,⟨Z2007,Z7069,Z2007,Z2007⟩,(R u64 Z3269 64)⟩,⟨⟨Z440,(R Z4895 u78 78),Z440,Z440⟩,⟨Z1331,Z6234,Z1331,Z1331⟩,⟨Z2247,Z7294,Z2247,Z2247⟩,Z3547⟩,⟨⟨(R Z676 u46 46),(R (R Z5118 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1490,Z6538,Z1490,Z1490⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7510 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4412,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5607 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z6905,Z1818,Z1818⟩,(R u121 Z2943 121)⟩,⟨⟨Z290,(R Z4756 u78 78),Z290,Z290⟩,⟨Z1205,Z5981,Z1205,Z1205⟩,⟨Z2056,(R Z7116 u116 116),Z2056,Z2056⟩,Z3352⟩,⟨⟨Z518,(R (R (R Z4966 u32 32) u79 79) u96 96),Z518,Z518⟩,⟨Z1370,Z6294,Z1370,Z1370⟩,⟨(R u106 Z2284 106),Z7337,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3593⟩,⟨⟨Z758,(R (R (R Z5239 u32 32) u96 96) u109 109),Z758,Z758⟩,⟨Z1520,(R Z6646 u116 116),Z1520,Z1520⟩,⟨Z2674,Z7661,Z2674,Z2674⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4448 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R (R Z5634 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R Z6930 u116 116),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z341 4),(R Z4819 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z6050,Z1235,Z1235⟩,⟨Z2083,Z7179,Z2083,Z2083⟩,Z3418⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1417 u32 32),Z6362,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u111 Z2444 111),Z7411,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3671⟩,⟨⟨(R u1 Z814 1),(R (R Z5350 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z6742,Z1568,Z1568⟩,(R u117 Z2748 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4596,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,(R (R Z5651 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6992,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z379 68),(R Z4842 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z6134,Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u122 122),Z7205,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3472⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5032 u79 79) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,Z6430,Z1447,Z1447⟩,⟨(R u111 Z2487 111),Z7444,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3738⟩,⟨⟨Z901,(R (R Z5509 u32 32) u96 96),Z901,Z901⟩,⟨(R Z1605 u79 79),Z6779,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u53 Z2809 53),(R Z4076 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4112 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R (R Z5516 u32 32) u96 96),Z915,Z915⟩,⟨(R u65 Z1698 65),Z6784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u1 Z180 1),Z4652,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1127 u118 118),Z5676,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u110 Z1961 110),Z7044,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3158⟩,⟨⟨(R u1 Z398 1),(R (R Z4882 u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R Z6162 u116 116),Z1311,Z1311⟩,⟨(R Z2215 u47 47),Z7232,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3498⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5043 u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1472,Z6470,Z1472,Z1472⟩,⟨Z2498,Z7454,Z2498,Z2498⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4264 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5591 u32 32) u96 96),Z970,Z970⟩,⟨Z1787,Z6843,Z1787,Z1787⟩,(R u57 Z2918 57)⟩,⟨⟨Z248,Z4716,Z248,Z248⟩,⟨Z1167,Z5861,Z1167,Z1167⟩,⟨(R u111 Z2018 111),Z7074,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z464 u42 42),(R Z4914 u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1340 u122 122),Z6250,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2267,Z7299,Z2267,Z2267⟩,Z3568⟩,⟨⟨Z708,(R (R Z5123 u32 32) u96 96),Z708,Z708⟩,⟨Z1499,(R Z6564 u116 116),Z1499,Z1499⟩,⟨Z2635,Z7568,Z2635,Z2635⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4428 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z6910,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2950 57)⟩,⟨⟨Z304,(R Z4781 u78 78),Z304,Z304⟩,⟨Z1212,Z5994,Z1212,Z1212⟩,⟨Z2066,Z7128,Z2066,Z2066⟩,Z3373⟩,⟨⟨(R Z545 u79 79),(R Z4977 u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,Z6312,Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u47 47),Z7347,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3611⟩,⟨⟨Z773,(R (R Z5246 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1547 u78 78) u96 96),Z6716,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2692,Z7754,Z2692,Z2692⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4458 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R (R Z5639 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u53 Z1888 53),Z6937,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),Z6074,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7186 u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3428⟩,⟨⟨(R u68 Z583 68),(R Z4999 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1423,Z6382,Z1423,Z1423⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7424,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3692⟩,⟨⟨(R u65 Z849 65),(R (R Z5431 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,Z6751,Z1573,Z1573⟩,(R u53 Z2754 53),(R Z4035 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4127,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z5520 u32 32) u96 96),Z940,Z940⟩,⟨Z1724,(R Z6791 u116 116),Z1724,Z1724⟩,(R u64 Z2868 64)⟩,⟨⟨(R u65 Z207 65),Z4668,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,Z5695,Z1135,Z1135⟩,⟨(R Z1973 u118 118),Z7056,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3211⟩,⟨⟨(R u65 Z422 65),(R Z4886 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z6182,Z1317,Z1317⟩,⟨(R u111 Z2222 111),(R Z7246 u116 116),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3505⟩,⟨⟨Z657,(R (R Z5060 u32 32) u96 96),Z657,Z657⟩,⟨Z1476,Z6498,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7477 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z5596 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,Z6885,Z1796,Z1796⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z275 u78 78),(R (R Z4737 u78 78) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1178 u119 119),Z5954,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2032,Z7085,Z2032,Z2032⟩,Z3317⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1349,Z6260,Z1349,Z1349⟩,⟨(R u106 Z2271 106),(R Z7305 u116 116),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3581⟩,⟨⟨Z716,Z5176,Z716,Z716⟩,⟨Z1507,(R Z6594 u116 116),Z1507,Z1507⟩,⟨(R (R Z2662 u116 116) u119 119),Z7580,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z6920,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z329 u79 79),(R Z4796 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1224,Z6010,Z1224,Z1224⟩,⟨Z2073,Z7158,Z2073,Z2073⟩,Z3384⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1391 u123 123),Z6322,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z7357,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3637⟩,⟨⟨(R Z784 u32 32),Z5324,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1551 u78 78),Z6733,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u53 Z2728 53),(R Z7810 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4465 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R (R Z5644 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6941,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),Z6106,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z7192,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3458⟩,⟨⟨(R u68 Z590 68),(R Z5007 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1435,Z6410,Z1435,Z1435⟩,⟨Z2472,Z7428,Z2472,Z2472⟩,Z3727⟩,⟨⟨Z873,(R (R Z5440 u32 32) u96 96),Z873,Z873⟩,⟨Z1594,Z6767,Z1594,Z1594⟩,(R u53 Z2758 53),(R Z4052 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4160 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R Z5559 u109 109),Z956,Z956⟩,⟨(R Z1738 u42 42),Z6818,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u65 Z214 65),Z4680,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5838,Z1153,Z1153⟩,⟨(R Z2001 u47 47),Z7062,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z430 65),(R Z4891 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,Z6210,Z1325,Z1325⟩,⟨(R u111 Z2233 111),Z7278,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3533⟩,⟨⟨Z664,(R (R Z5102 u32 32) u96 96),Z664,Z664⟩,⟨Z1484,Z6513,Z1484,Z1484⟩,⟨Z2581,Z7501,Z2581,Z2581⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4370 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5604 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,Z6892,Z1814,Z1814⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z4748 u78 78) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1186,Z5970,Z1186,Z1186⟩,⟨Z2044,Z7108,Z2044,Z2044⟩,Z3337⟩,⟨⟨Z514,(R (R (R Z4953 u32 32) u79 79) u96 96),Z514,Z514⟩,⟨Z1367,Z6270,Z1367,Z1367⟩,⟨Z2278,Z7332,Z2278,Z2278⟩,Z3587⟩,⟨⟨(R Z728 u47 47),(R (R Z5235 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1517,(R Z6622 u116 116),Z1517,Z1517⟩,⟨Z2669,(R Z7621 u116 116),Z2669,Z2669⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4444 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z6924,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z335 4),(R Z4810 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1232 u96 96),Z6038,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2080,Z7176,Z2080,Z2080⟩,Z3413⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,Z6350,Z1398,Z1398⟩,⟨(R u111 Z2432 111),Z7383,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3647⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5347 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1565,Z6738,Z1565,Z1565⟩,(R u53 Z2735 53),(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4504,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,(R (R Z5648 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1924,Z6976,Z1924,Z1924⟩,Z3105⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z6122,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7196,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3469⟩,⟨⟨Z603,(R Z5027 u79 79),Z603,Z603⟩,⟨(R Z1443 u96 96),Z6418,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u111 (R u110 Z2482 110) 111),Z7435,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,Z3733⟩,⟨⟨Z887,Z5494,Z887,Z887⟩,⟨(R (R Z1602 u79 79) u96 96),Z6773,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2762 53),(R Z4068 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4202 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,Z5582,Z966,Z966⟩,⟨Z1765,Z6829,Z1765,Z1765⟩,(R (R (R Z2909 u118 118) u119 119) u128 128)⟩,⟨⟨Z228,Z4692,Z228,Z228⟩,⟨Z1158,Z5848,Z1158,Z1158⟩,⟨(R u111 Z2008 111),Z7070,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u64 Z3270 64)⟩,⟨⟨Z446,(R Z4898 u78 78),Z446,Z446⟩,⟨(R Z1336 u122 122),Z6236,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2248,Z7295,Z2248,Z2248⟩,Z3548⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1495,Z6544,Z1495,Z1495⟩,⟨(R (R Z2611 u118 118) u122 122),Z7512,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4420,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z6906,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2944 121)⟩,⟨⟨Z291,(R Z4761 u78 78),Z291,Z291⟩,⟨(R Z1207 u32 32),Z5982,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2059,Z7118,Z2059,Z2059⟩,Z3353⟩,⟨⟨(R Z540 u79 79),(R Z4972 u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1372,Z6298,Z1372,Z1372⟩,⟨Z2287,Z7338,Z2287,Z2287⟩,Z3594⟩,⟨⟨Z759,(R (R Z5240 u32 32) u96 96),Z759,Z759⟩,⟨Z1531,Z6654,Z1531,Z1531⟩,⟨Z2677,(R Z7676 u116 116),Z2677,Z2677⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4450 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R Z5635 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6933,Z1871,Z1871⟩,Z3052⟩,⟨⟨(R u4 Z345 4),(R Z4820 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z6054,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z7180,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1418,Z6366,Z1418,Z1418⟩,⟨(R u111 (R Z2448 u109 109) 111),Z7414,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R (R Z5351 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1569,Z6743,Z1569,Z1569⟩,(R u117 Z2749 117),(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4608,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R (R Z5652 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1949 u46 46),Z7022,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z384,(R Z4852 u78 78),Z384,Z384⟩,⟨Z1300,Z6138,Z1300,Z1300⟩,⟨Z2189,Z7217,Z2189,Z2189⟩,Z3488⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5033 u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1450,(R Z6442 u116 116),Z1450,Z1450⟩,⟨(R u111 Z2489 111),Z7447,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3739⟩,⟨⟨Z908,(R (R Z5510 u32 32) u96 96),Z908,Z908⟩,⟨Z1659,Z6780,Z1659,Z1659⟩,(R u53 Z2810 53),(R Z4080 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4116 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5517 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1700 65),Z6785,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u1 Z186 1),Z4656,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1128 u118 118),Z5679,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,Z7048,Z1963,Z1963⟩,(R u64 Z3171 64)⟩,⟨⟨(R u65 Z415 65),(R Z4883 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,Z6170,Z1313,Z1313⟩,⟨(R u111 Z2216 111),Z7233,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3500⟩,⟨⟨Z653,(R Z5044 u79 79),Z653,Z653⟩,⟨Z1473,Z6474,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7455,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4312,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z5593 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z6869,Z1788,Z1788⟩,(R u57 Z2920 57)⟩,⟨⟨Z249,Z4720,Z249,Z249⟩,⟨Z1169,Z5870,Z1169,Z1169⟩,⟨(R u111 Z2021 111),Z7076,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z465 u42 42),(R Z4917 u79 79),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1341,Z6254,Z1341,Z1341⟩,⟨(R Z2268 u42 42),Z7300,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3569⟩,⟨⟨Z710,(R (R Z5124 u32 32) u96 96),Z710,Z710⟩,⟨Z1500,Z6570,Z1500,Z1500⟩,⟨Z2639,(R Z7576 u116 116),Z2639,Z2639⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4434 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R (R Z5623 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z6911,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2951 57)⟩,⟨⟨Z317,(R (R (R Z4786 u32 32) u78 78) u96 96),Z317,Z317⟩,⟨Z1215,Z5998,Z1215,Z1215⟩,⟨Z2068,Z7131,Z2068,Z2068⟩,Z3375⟩,⟨⟨Z546,(R Z4978 u79 79),Z546,Z546⟩,⟨Z1384,Z6314,Z1384,Z1384⟩,⟨(R Z2320 u46 46),Z7353,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3613⟩,⟨⟨(R Z779 u32 32),Z5313,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1548 u96 96),Z6719,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2721 53),Z7782,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4460 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,(R (R Z5640 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u53 Z1891 53),Z6938,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z3072⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z6078,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7189,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3430⟩,⟨⟨(R u68 Z586 68),(R Z5000 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1424,(R Z6394 u116 116),Z1424,Z1424⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z7425,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1578 u32 32),Z6755,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u53 Z2755 53),(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4138 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5524 u109 109),Z941,Z941⟩,⟨(R Z1734 u42 42),Z6796,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u65 Z208 65),Z4672,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,Z5698,Z1137,Z1137⟩,⟨Z1977,Z7057,Z1977,Z1977⟩,(R u64 Z3216 64)⟩,⟨⟨(R u65 Z424 65),(R Z4887 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,Z6190,Z1319,Z1319⟩,⟨Z2224,Z7248,Z2224,Z2224⟩,Z3527⟩,⟨⟨Z658,(R (R Z5075 u32 32) u96 96),Z658,Z658⟩,⟨Z1478,Z6502,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7490,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4344,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z5597 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z6886,Z1802,Z1802⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z276 u78 78),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1179 u119 119),Z5958,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2033,Z7087,Z2033,Z2033⟩,Z3319⟩,⟨⟨(R Z487 u78 78),(R Z4938 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,Z6262,Z1358,Z1358⟩,⟨(R u106 Z2272 106),Z7311,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3583⟩,⟨⟨Z717,(R (R Z5195 u32 32) u96 96),Z717,Z717⟩,⟨Z1508,Z6602,Z1508,Z1508⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z7586 u116 116),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4441 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z6921,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z332 u79 79),(R Z4797 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),(R Z6022 u116 116),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2076,(R Z7161 u116 116),Z2076,Z2076⟩,Z3385⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1392 u123 123),Z6326,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u110 Z2388 110),(R Z7360 u116 116),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3639⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5327 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6735,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7835 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3887⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4466 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,(R (R Z5645 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R Z6944 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),Z6110,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2166 106),Z7193,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3462⟩,⟨⟨(R u68 Z592 68),(R Z5008 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1436,Z6412,Z1436,Z1436⟩,⟨(R u64 Z2473 64),Z7429,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3729⟩,⟨⟨Z877,(R (R Z5441 u32 32) u96 96),Z877,Z877⟩,⟨Z1597,Z6768,Z1597,Z1597⟩,(R u53 Z2759 53),(R Z4056 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5564 u109 109),Z958,Z958⟩,⟨(R u106 Z1743 106),Z6819,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u65 Z218 65),Z4681,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,Z5839,Z1155,Z1155⟩,⟨(R Z2003 u47 47),Z7063,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u65 Z431 65),(R Z4893 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,Z6214,Z1326,Z1326⟩,⟨(R Z2239 u123 123),(R Z7281 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3540⟩,⟨⟨Z666,Z5108,Z666,Z666⟩,⟨Z1485,Z6514,Z1485,Z1485⟩,⟨Z2582,Z7502,Z2582,Z2582⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4372 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5605 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,Z6901,Z1815,Z1815⟩,(R u121 Z2941 121)⟩,⟨⟨Z281,(R (R Z4750 u78 78) u79 79),Z281,Z281⟩,⟨(R Z1203 u32 32),Z5974,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,Z7112,Z2052,Z2052⟩,Z3341⟩,⟨⟨Z515,(R Z4963 u79 79),Z515,Z515⟩,⟨Z1368,Z6274,Z1368,Z1368⟩,⟨(R u106 Z2280 106),Z7333,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3589⟩,⟨⟨(R Z729 u47 47),(R (R Z5236 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1518,Z6630,Z1518,Z1518⟩,⟨Z2671,Z7638,Z2671,Z2671⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4446 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R Z5632 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),Z6925,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z339 4),(R Z4812 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1233 u96 96),Z6042,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2081,Z7177,Z2081,Z2081⟩,Z3415⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,Z6354,Z1404,Z1404⟩,⟨(R u111 Z2433 111),(R Z7386 u116 116),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3649⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1566,Z6739,Z1566,Z1566⟩,(R u53 Z2736 53),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4512,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R (R Z5649 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1937,Z6977,Z1937,Z1937⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1282,Z6126,Z1282,Z1282⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7197,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3470⟩,⟨⟨Z609,(R Z5028 u79 79),Z609,Z609⟩,⟨(R Z1445 u96 96),Z6422,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 (R u110 Z2484 110) 111),Z7438,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,Z3735⟩,⟨⟨Z888,Z5496,Z888,Z888⟩,⟨(R (R Z1603 u79 79) u96 96),Z6774,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2763 53),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4204 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,Z5584,Z967,Z967⟩,⟨Z1770,Z6830,Z1770,Z1770⟩,(R (R (R Z2911 u116 116) u118 118) u128 128)⟩,⟨⟨Z237,Z4696,Z237,Z237⟩,⟨Z1160,Z5849,Z1160,Z1160⟩,⟨Z2010,Z7071,Z2010,Z2010⟩,(R u64 Z3272 64)⟩,⟨⟨Z452,(R Z4899 u78 78),Z452,Z452⟩,⟨(R Z1337 u122 122),Z6238,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2259,Z7296,Z2259,Z2259⟩,Z3550⟩,⟨⟨(R Z678 u46 46),(R (R Z5120 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1496,Z6546,Z1496,Z1496⟩,⟨Z2613,(R Z7520 u116 116),Z2613,Z2613⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4422 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5618 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z6907,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z301,(R Z4764 u78 78),Z301,Z301⟩,⟨(R Z1208 u32 32),Z5986,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2060,Z7122,Z2060,Z2060⟩,Z3355⟩,⟨⟨(R Z541 u79 79),(R Z4973 u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1373,Z6302,Z1373,Z1373⟩,⟨Z2293,(R Z7341 u116 116),Z2293,Z2293⟩,Z3595⟩,⟨⟨Z760,(R (R Z5243 u32 32) u96 96),Z760,Z760⟩,⟨Z1533,(R Z6666 u116 116),Z1533,Z1533⟩,⟨Z2680,Z7688,Z2680,Z2680⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4452 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z5636 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6934,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u64 Z3064 64)⟩,⟨⟨(R u4 Z346 4),(R Z4822 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z6058,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z7181,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3424⟩,⟨⟨(R u68 Z577 68),(R Z4991 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),Z6370,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z7417,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3683⟩,⟨⟨(R u65 Z840 65),(R (R Z5418 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1570,(R Z6746 u116 116),Z1570,Z1570⟩,(R u117 Z2750 117),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4616,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u118 118),Z5654,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u110 Z1952 110),Z7037,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z387,(R Z4855 u78 78),Z387,Z387⟩,⟨Z1302,Z6142,Z1302,Z1302⟩,⟨Z2198,Z7220,Z2198,Z2198⟩,Z3489⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5034 u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1469,Z6450,Z1469,Z1469⟩,⟨(R u110 Z2491 110),Z7448,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3741⟩,⟨⟨Z911,(R (R Z5512 u32 32) u96 96),Z911,Z911⟩,⟨(R u1 Z1663 1),Z6781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2817 53),(R Z4088 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4118 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R Z5518 u32 32) u96 96),Z935,Z935⟩,⟨Z1706,Z6787,Z1706,Z1706⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z202 65),Z4657,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,Z5693,Z1129,Z1129⟩,⟨(R u110 Z1965 110),Z7053,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z418 65),(R Z4884 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,Z6174,Z1315,Z1315⟩,⟨Z2219,(R Z7236 u116 116),Z2219,Z2219⟩,Z3501⟩,⟨⟨Z654,(R Z5045 u79 79),Z654,Z654⟩,⟨Z1474,(R Z6486 u116 116),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7456,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4318 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z5594 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z6872 u116 116),Z1789,Z1789⟩,(R u57 Z2922 57)⟩,⟨⟨Z250,Z4724,Z250,Z250⟩,⟨Z1172,Z5871,Z1172,Z1172⟩,⟨(R Z2026 u119 119),Z7077,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R Z466 u42 42),(R Z4918 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1346,Z6256,Z1346,Z1346⟩,⟨(R u106 Z2269 106),Z7301,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3575⟩,⟨⟨Z711,(R (R Z5125 u32 32) u96 96),Z711,Z711⟩,⟨Z1505,Z6578,Z1505,Z1505⟩,⟨(R (R (R Z2660 u116 116) u119 119) u123 123),Z7578,(R (R (R Z2660 u116 116) u119 119) u123 123),(R (R (R Z2660 u116 116) u119 119) u123 123)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4436 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z6915 u116 116),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2953 57)⟩,⟨⟨Z323,(R Z4792 u78 78),Z323,Z323⟩,⟨Z1218,Z6002,Z1218,Z1218⟩,⟨Z2070,Z7132,Z2070,Z2070⟩,Z3378⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1389 u123 123),Z6316,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2321 u47 47),Z7355,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3620⟩,⟨⟨Z780,(R (R Z5314 u32 32) u96 96),Z780,Z780⟩,⟨(R (R Z1549 u78 78) u96 96),Z6725,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2724 53),Z7803,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4462 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z5642 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1900 117),Z6939,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3076⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z6082,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z7190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3451⟩,⟨⟨(R u68 Z587 68),(R Z5001 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1429,Z6402,Z1429,Z1429⟩,⟨Z2454,Z7426,Z2454,Z2454⟩,Z3719⟩,⟨⟨Z859,(R (R Z5436 u32 32) u96 96),Z859,Z859⟩,⟨Z1590,Z6764,Z1590,Z1590⟩,(R u53 Z2756 53),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4140 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5552,Z942,Z942⟩,⟨Z1735,Z6809,Z1735,Z1735⟩,(R u64 Z2877 64)⟩,⟨⟨(R u65 Z212 65),Z4674,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5699,Z1146,Z1146⟩,⟨Z1984,Z7058,Z1984,Z1984⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z427 65),(R Z4889 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,Z6202,Z1320,Z1320⟩,⟨(R u111 Z2226 111),Z7259,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3530⟩,⟨⟨Z660,(R (R Z5089 u32 32) u96 96),Z660,Z660⟩,⟨Z1479,Z6506,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7491,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4352,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,Z6889,Z1808,Z1808⟩,(R u57 Z2929 57)⟩,⟨⟨Z277,(R (R Z4744 u78 78) u79 79),Z277,Z277⟩,⟨(R Z1181 u119 119),Z5962,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2034,Z7098,Z2034,Z2034⟩,Z3327⟩,⟨⟨Z493,(R (R (R Z4939 u32 32) u79 79) u96 96),Z493,Z493⟩,⟨Z1363,Z6266,Z1363,Z1363⟩,⟨Z2274,Z7323,Z2274,Z2274⟩,Z3585⟩,⟨⟨Z719,(R (R Z5209 u32 32) u96 96),Z719,Z719⟩,⟨Z1509,Z6606,Z1509,Z1509⟩,⟨Z2667,Z7588,Z2667,Z2667⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4442 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z6922,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z333 u79 79),(R Z4799 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1230 u96 96),Z6030,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2077,Z7173,Z2077,Z2077⟩,Z3386⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1393 u123 123),Z6330,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z7364,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3642⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1553,Z6736,Z1553,Z1553⟩,(R u53 Z2731 53),Z3892⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4467 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5646 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z6961,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),Z6114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7194,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3465⟩,⟨⟨Z599,(R Z5010 u79 79),Z599,Z599⟩,⟨(R Z1441 u96 96),Z6414,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u64 Z2474 64),(R Z7432 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3730⟩,⟨⟨Z882,(R (R Z5442 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1600 u79 79) u96 96),Z6769,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 Z2760 53),(R Z4060 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4180,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5565 u109 109),Z961,Z961⟩,⟨(R u106 Z1755 106),Z6823,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u65 Z219 65),Z4683,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,Z5843,Z1156,Z1156⟩,⟨(R u111 Z2005 111),(R Z7066 u116 116),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u64 Z3267 64)⟩,⟨⟨Z436,(R Z4894 u78 78),Z436,Z436⟩,⟨Z1328,(R Z6226 u116 116),Z1328,Z1328⟩,⟨Z2242,Z7293,Z2242,Z2242⟩,Z3546⟩,⟨⟨Z669,(R (R Z5116 u32 32) u96 96),Z669,Z669⟩,⟨Z1487,(R Z6526 u116 116),Z1487,Z1487⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7506,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4392 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5606 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,Z6902,Z1817,Z1817⟩,(R u121 Z2942 121)⟩,⟨⟨Z289,(R (R (R Z4755 u32 32) u78 78) u96 96),Z289,Z289⟩,⟨(R Z1204 u32 32),Z5978,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2055,Z7113,Z2055,Z2055⟩,Z3351⟩,⟨⟨Z517,(R Z4964 u79 79),Z517,Z517⟩,⟨Z1369,(R Z6286 u116 116),Z1369,Z1369⟩,⟨(R u106 Z2282 106),Z7334,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3591⟩,⟨⟨(R Z731 u47 47),(R (R Z5238 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1519,Z6634,Z1519,Z1519⟩,⟨Z2672,(R Z7641 u116 116),Z2672,Z2672⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4447 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R (R Z5633 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z6926,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),Z6046,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2082,Z7178,Z2082,Z2082⟩,Z3417⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),Z6358,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2435 111),Z7402,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3651⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5349 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1567,Z6740,Z1567,Z1567⟩,(R u117 Z2747 117),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4528,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z5650 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1945 u46 46),(R Z6990 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z378 68),(R Z4838 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z6130,Z1288,Z1288⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7200 u116 116),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3471⟩,⟨⟨Z615,(R (R Z5029 u79 79) u109 109),Z615,Z615⟩,⟨(R Z1446 u96 96),Z6426,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2485 111),Z7439,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3737⟩,⟨⟨Z895,Z5500,Z895,Z895⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6777 u116 116),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2808 53),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,(R (R Z5587 u32 32) u96 96),Z968,Z968⟩,⟨Z1773,Z6834,Z1773,Z1773⟩,(R u57 Z2916 57)⟩,⟨⟨Z242,Z4697,Z242,Z242⟩,⟨Z1161,Z5852,Z1161,Z1161⟩,⟨(R u111 Z2012 111),Z7072,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u64 Z3275 64)⟩,⟨⟨Z461,(R Z4901 u78 78),Z461,Z461⟩,⟨(R Z1338 u122 122),Z6242,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2264 u42 42),Z7297,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3563⟩,⟨⟨Z706,(R (R Z5121 u32 32) u96 96),Z706,Z706⟩,⟨Z1497,Z6550,Z1497,Z1497⟩,⟨Z2623,Z7522,Z2623,Z2623⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4424 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z6908,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2947 57)⟩,⟨⟨Z302,(R (R (R Z4771 u32 32) u78 78) u96 96),Z302,Z302⟩,⟨Z1209,Z5990,Z1209,Z1209⟩,⟨Z2062,Z7123,Z2062,Z2062⟩,Z3357⟩,⟨⟨Z543,(R Z4975 u79 79),Z543,Z543⟩,⟨Z1375,Z6306,Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u47 47),Z7343,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3596⟩,⟨⟨Z762,(R (R Z5244 u32 32) u96 96),Z762,Z762⟩,⟨Z1535,(R Z6682 u116 116),Z1535,Z1535⟩,⟨Z2690,(R Z7695 u116 116),Z2690,Z2690⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4454 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1070,(R (R Z5637 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1879 53),Z6935,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z347 4),(R Z4825 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),Z6066,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),Z7182,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3425⟩,⟨⟨(R u68 Z580 68),(R Z4995 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z6374,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z7418,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3684⟩,⟨⟨(R u65 Z843 65),Z5424,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,Z6748,Z1571,Z1571⟩,(R u117 Z2751 117),(R Z4028 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4648 u109 109),Z175,Z175⟩,⟨(R Z1125 u118 118),Z5659,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1954,Z7038,Z1954,Z1954⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z389 1),(R Z4871 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,Z6146,Z1305,Z1305⟩,⟨(R Z2210 u47 47),Z7228,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3493⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5035 u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1470,Z6454,Z1470,Z1470⟩,⟨(R u110 Z2493 110),(R Z7451 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3756⟩,⟨⟨Z913,(R (R (R Z5513 u32 32) u96 96) u109 109),Z913,Z913⟩,⟨(R u65 Z1689 65),Z6782,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2818 53),(R (R Z4092 u79 79) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27182 ok27182)
