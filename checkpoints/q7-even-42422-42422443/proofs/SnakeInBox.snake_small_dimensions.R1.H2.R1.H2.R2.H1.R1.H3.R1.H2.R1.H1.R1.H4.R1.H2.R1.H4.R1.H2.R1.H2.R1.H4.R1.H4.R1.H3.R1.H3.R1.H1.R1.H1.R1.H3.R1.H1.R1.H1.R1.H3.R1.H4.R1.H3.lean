import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s16594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135032461027147876) (lf 90117) (lf 90117)) (node (lf 101716973625493) (lf 124804099932174) (lf 101716973625493) (lf 101716973625493)) (lf 1958115) (lf 98964972404764)) (node (node (lf 80999653353768227677749252) (lf 9371909855430677545006) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8523341879) (lf 124807857963078) (lf 8523341879) (lf 8523341879)) (lf 8389566517) (lf 112159112429644)) (node (node (lf 10404224881745549475850) (lf 9371864826031473524794) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 927853687049044106) (lf 96762392346656) (lf 927853687049044106) (lf 927853687049044106)) (lf 3326223) (lf 810743593928343580)) (node (node (lf 15637749925) (lf 9298185947122674466894) (lf 15637749925) (lf 15637749925)) (lf 16913170636) (lf 3424599) (lf 112160789856300))) (node (node (node (lf 1597587) (lf 963872580610506796) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 124804636737558) (lf 3825655861) (lf 3825655861)) (lf 16980484325) (lf 139648580960263)) (node (node (lf 2214731789) (lf 9298086853637220974644) (lf 2214731789) (lf 2214731789)) (node (lf 4094107681) (lf 76971182915596) (lf 4094107681) (lf 4094107681)) (lf 8523800631) (lf 117656670568534)) (node (node (lf 33537050976269) (lf 8412679170193105797178) (lf 33537050976269) (lf 33537050976269)) (node (lf 1071970524325265550) (lf 8560081975002093977638) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3162407) (lf 1144013269854748700)) (node (node (lf 90673421238057828838834188) (lf 9298185950421209350228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1859747) (lf 3506533) (lf 98966650617908))) (node (node (node (lf 1171591) (lf 116554273030188) (lf 1171591) (lf 1171591)) (node (lf 9224227824150619963546) (lf 15234367520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040714415) (lf 95666437832750)) (node (node (lf 12013723795) (lf 954865381221548086) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311491) (lf 82472901722126) (lf 125907840311491) (lf 125907840311491)) (lf 2089211) (lf 1144039658134208517)) (node (node (lf 1351717) (lf 9372080998813587701818) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 127555697705016) (lf 1744981) (lf 1744981)) (lf 3424567) (lf 112157702848540)) (node (node (lf 1450033) (lf 1135032458745249882) (lf 1450033) (lf 1450033)) (lf 9076870068535266394310) (lf 3359091) (lf 1144016570537721914))) (node (node (node (lf 1646745) (lf 1135032458745249836) (lf 1646745) (lf 1646745)) (node (lf 8389107757) (lf 1044959919931719728) (lf 8389107757) (lf 8389107757)) (lf 2007267) (lf 8926216246)) (node (node (lf 3825410071) (lf 117655261069366) (lf 3825410071) (lf 3825410071)) (node (lf 8486466154191170060422) (lf 6789194534027151147028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3162371) (lf 113260301500444)) (node (node (lf 2751782949) (lf 1035940071998275660) (lf 2751782949) (lf 2751782949)) (lf 118211661586583) (lf 3260743) (lf 125351037190172)) (node (node (lf 3691421747) (lf 1022401787203895308) (lf 3691421747) (lf 3691421747)) (lf 128108541313192) (lf 3391869) (lf 1026937273877037140)))) (node (node (node (node (lf 155655) (lf 139648580960368) (lf 155655) (lf 155655)) (node (lf 9002857885867424759972) (lf 1022401787740766228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224444023323630321834) (lf 8926216220)) (node (node (lf 112159649513604) (lf 1026916380069101614) (lf 112159649513604) (lf 112159649513604)) (node (lf 69823216672815) (lf 15234433104) (lf 69823216672815) (lf 69823216672815)) (lf 16980549861) (lf 1026933973664432206)) (node (node (lf 86871821664394) (lf 8412643141396086767674) (lf 86871821664394) (lf 86871821664394)) (node (lf 12249124497688531386436) (lf 12616957984) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3227927) (lf 927837185984806940)) (node (node (lf 3959808043) (lf 1144027563506401358) (lf 3959808043) (lf 3959808043)) (lf 2089167) (lf 3359067) (lf 10604118060))) (node (node (node (lf 106501) (lf 927853678659469356) (lf 106501) (lf 106501)) (node (lf 12416614552) (lf 1022413882771505178) (lf 12416614552) (lf 12416614552)) (lf 8523751535) (lf 102263507337260)) (node (node (lf 5436088337) (lf 954862084565925940) (lf 5436088337) (lf 5436088337)) (node (lf 1441185969646010416) (lf 792710505600253964) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16577781975) (lf 125353251864666)) (node (node (lf 10671579287) (lf 9371909862027747311674) (lf 10671579287) (lf 10671579287)) (node (lf 12396716465226540187664) (lf 101166881374256) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3457325) (lf 125351036895260)) (node (node (lf 26941189349391) (lf 1144030862041284692) (lf 26941189349391) (lf 26941189349391)) (lf 107598678076771388835266596) (lf 3309929) (lf 116558836432950))) (node (node (node (lf 139269) (lf 1144030862041055276) (lf 139269) (lf 139269)) (node (lf 4094124085) (lf 1022418281489170468) (lf 4094124085) (lf 4094124085)) (lf 13577312605488510992432) (lf 1135002772535476270)) (node (node (lf 83418980732527781374738436) (lf 963883575726948406) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8412670170696942895236) (lf 747675608838094862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1711436586065756220) (lf 126452763590758)) (node (node (lf 810740302977712260) (lf 927853680941187148) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933972254741) (lf 127556503011396) (lf 48933972254741) (lf 48933972254741)) (lf 3473723) (lf 113255738097692)) (node (node (lf 3288719377) (lf 139646433362010) (lf 3288719377) (lf 3288719377)) (lf 1908841) (lf 3506547) (lf 112160789971020))) (node (node (node (lf 1006739467) (lf 954858784151748654) (lf 1006739467) (lf 1006739467)) (node (lf 68723570810909) (lf 846777893270290488) (lf 68723570810909) (lf 68723570810909)) (lf 2056419) (lf 139646903238710)) (node (node (lf 5972893717) (lf 7516930102) (lf 5972893717) (lf 5972893717)) (node (lf 5436416069) (lf 7231952420594004721684) (lf 5436416069) (lf 5436416069)) (lf 3514795) (lf 125354929586204)) (node (node (lf 3288670245) (lf 954876376740692046) (lf 3288670245) (lf 3288670245)) (lf 5973401685) (lf 3457357) (lf 139646433181724)) (node (node (lf 92484965266054652776169490) (lf 828739303894351884) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 893003) (lf 3506557) (lf 117658348109910)))) (node (node (node (node (lf 1138821) (lf 837768490630152236) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424645268) (lf 1022418280415428628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7584194637) (lf 102265185673274)) (node (node (lf 9961593089371192508422) (lf 7600977391653600460852) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 140200551768223) (lf 811096) (lf 140200551768223) (lf 140200551768223)) (lf 16443547829) (lf 1026937269984591877)) (node (node (lf 18143888236565) (lf 9371873833230728282170) (lf 18143888236565) (lf 18143888236565)) (node (lf 1062962225558880396) (lf 747687703466000420) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3244315) (lf 1026916379263352860)) (node (node (lf 12550758563) (lf 963886876006727764) (lf 12550758563) (lf 12550758563)) (lf 17114521759) (lf 3490139) (lf 95668115554350))) (node (node (node (lf 1155205) (lf 1144026463994478636) (lf 1155205) (lf 1155205)) (node (lf 1531963) (lf 1022425977399590938) (lf 1531963) (lf 1531963)) (lf 7449927759) (lf 8926396460)) (node (node (lf 11879456909) (lf 98963563429940) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 7231952416195958210572) (lf 4765294659) (lf 4765294659)) (lf 1693418338862825528) (lf 138547391594586)) (node (node (lf 2214830105) (lf 1135009369000984634) (lf 2214830105) (lf 2214830105)) (node (lf 5704933443) (lf 11811815472) (lf 5704933443) (lf 5704933443)) (lf 3162419) (lf 918836583665713180)) (node (node (lf 91277957943850287122169870) (lf 1135024762163773526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9003056068993060733092) (lf 3457387) (lf 139648580960310))) (node (node (node (lf 1187973) (lf 1144031961552699436) (lf 1187973) (lf 1187973)) (node (lf 33539064504349) (lf 15235055652) (lf 33539064504349) (lf 33539064504349)) (lf 958515) (lf 98964972716084)) (node (node (lf 954862087049461892) (lf 1135020364117164086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 47834057990211) (lf 104463134605326) (lf 47834057990211) (lf 47834057990211)) (lf 16980484285) (lf 139646903238768)) (node (node (lf 1368103) (lf 954875277229064268) (lf 1368103) (lf 1368103)) (lf 14295802005) (lf 3375425) (lf 116554273030172)) (node (node (lf 7583703057) (lf 1144039658134306916) (lf 7583703057) (lf 7583703057)) (lf 7584161893) (lf 3408249) (lf 954876381304094798))) (node (node (node (lf 10403029131) (lf 9298086850338686091310) (lf 10403029131) (lf 10403029131)) (node (lf 138551150198964) (lf 124806918504504) (lf 138551150198964) (lf 138551150198964)) (lf 9224480056518695862450) (lf 102263507779642)) (node (node (lf 10268893333) (lf 138546787516470) (lf 10268893333) (lf 10268893333)) (node (lf 7047159881) (lf 10335027226) (lf 7047159881) (lf 7047159881)) (lf 3211529) (lf 95660598984732)) (node (node (lf 7046832169) (lf 9371900865823608832078) (lf 7046832169) (lf 7046832169)) (lf 1558312547387064394) (lf 3244369) (lf 126451354222620)) (node (node (lf 1482805) (lf 124803965714444) (lf 1482805) (lf 1482805)) (lf 909355) (lf 3408255) (lf 1144031963700510806)))) (node (node (node (node (lf 1204363) (lf 1144013269854748716) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407757334) (lf 124804502585364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315693613) (lf 10604290160)) (node (node (lf 1187857) (lf 7822347327737772490804) (lf 1187857) (lf 1187857)) (node (lf 4228325425) (lf 81373255860236) (lf 4228325425) (lf 4228325425)) (lf 974935) (lf 1135023663256404052)) (node (node (lf 33537051025429) (lf 8486457139288823463994) (lf 33537051025429) (lf 33537051025429)) (node (lf 12322920481182758551622) (lf 103365099356196) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3211553) (lf 918833285130780700)) (node (node (lf 33538124849165) (lf 116555749474388) (lf 33538124849165) (lf 33538124849165)) (lf 843875) (lf 3375461) (lf 918833290633904180))) (node (node (node (lf 122887) (lf 113257214492716) (lf 122887) (lf 122887)) (node (lf 94905178124558541550600218) (lf 15234973722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 17114718439) (lf 837765197128482862)) (node (node (lf 3422773267) (lf 9371981916323250487348) (lf 3422773267) (lf 3422773267)) (node (lf 55531042021443) (lf 9395896332) (lf 55531042021443) (lf 55531042021443)) (lf 1040507) (lf 125353251962980)) (node (node (lf 3422855203) (lf 9298194943326812946490) (lf 3422855203) (lf 3422855203)) (node (lf 14295916691) (lf 846777890921480248) (lf 14295916691) (lf 14295916691)) (lf 3424565) (lf 1144016568389681180)) (node (node (lf 8781505959783715651750) (lf 1135024762163953750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 108203214782563847118798918) (lf 3441009) (lf 1026922980225876026))) (node (node (node (lf 1253521) (lf 138546787336236) (lf 1253521) (lf 1253521)) (node (lf 4094074925) (lf 124805710479398) (lf 4094074925) (lf 4094074925)) (lf 811059) (lf 1144013270325116980)) (node (node (lf 7895918115861830975622) (lf 1135023662652096566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821735768226848774) (lf 127552879132686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1720444884832141374) (lf 98966650126364)) (node (node (lf 783718705347707014) (lf 9371909871923351961676) (lf 783718705347707014) (lf 783718705347707014)) (lf 48934106488855) (lf 3547567) (lf 117653784674332)) (node (node (lf 11879694480) (lf 1144052852273938544) (lf 11879694480) (lf 11879694480)) (lf 108807456308923179341512744) (lf 3506553) (lf 1135020366399242318))) (node (node (node (lf 13624369291) (lf 9298113871936450363438) (lf 13624369291) (lf 13624369291)) (node (lf 4228341815) (lf 12349038648) (lf 4228341815) (lf 4228341815)) (lf 958549) (lf 963882479369502796)) (node (node (lf 32437539397651) (lf 7822338323837052616762) (lf 32437539397651) (lf 32437539397651)) (node (lf 5302231115) (lf 104463939911706) (lf 5302231115) (lf 5302231115)) (lf 3326217) (lf 125351036813340)) (node (node (lf 12416524455) (lf 9371909873022863589454) (lf 12416524455) (lf 12416524455)) (lf 1745101) (lf 3473749) (lf 95668115193900)) (node (node (lf 101716973740181) (lf 1022401787338113038) (lf 101716973740181) (lf 101716973740181)) (lf 109412288176133264657432618) (lf 3539327) (lf 138549069316186))))) (node (node (node (node (node (lf 155653) (lf 1144039660281905252) (lf 155653) (lf 155653)) (node (lf 134702591025317) (lf 15234875406) (lf 134702591025317) (lf 134702591025317)) (lf 1958059) (lf 98965106622492)) (node (node (lf 81000833945388945089052676) (lf 1026916379263713326) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8523341871) (lf 124807858028614) (lf 8523341871) (lf 8523341871)) (lf 7852564565) (lf 1135019265209892940)) (node (node (lf 10404368996933625331722) (lf 7822347331036307374138) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1679437) (lf 11811553312) (lf 1679437) (lf 1679437)) (lf 3195157) (lf 95661135872028)) (node (node (lf 12416589993) (lf 9371972923417646891086) (lf 12416589993) (lf 12416589993)) (lf 1761487) (lf 3178841) (lf 116558836432940))) (node (node (node (lf 1597603) (lf 102260621656108) (lf 1597603) (lf 1597603)) (node (lf 466999) (lf 124804636803094) (lf 466999) (lf 466999)) (lf 15906676941) (lf 95666437472300)) (node (node (lf 3288473613) (lf 9371873829932193398836) (lf 3288473613) (lf 3288473613)) (node (lf 4094042145) (lf 9395503116) (lf 4094042145) (lf 4094042145)) (lf 7986798679) (lf 117656804786262)) (node (node (lf 10478020867438799962132) (lf 8486466146488078221370) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 62127843434573) (lf 8560118003799113007142) (lf 62127843434573) (lf 62127843434573)) (lf 3260711) (lf 112155286749212)) (node (node (lf 90673421238059478307602444) (lf 9371972926716181774420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 57731139018789) (lf 3359079) (lf 1144013272002838580))) (node (node (node (lf 1237127) (lf 1026937269984591916) (lf 1237127) (lf 1237127)) (node (lf 9224218816401005428890) (lf 15234433056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 62129856716849) (lf 1026916381478387758)) (node (node (lf 14161207443) (lf 963872580610506806) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 9529720846) (lf 125908377247941) (lf 125908377247941)) (lf 2056379) (lf 1144039658604183652)) (node (node (lf 55528894341157) (lf 7822347340931912024140) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972369477) (lf 127555966140476) (lf 48933972369477) (lf 48933972369477)) (lf 3359035) (lf 1135019264605519900)) (node (node (lf 3288719405) (lf 1144039658134208602) (lf 3288719405) (lf 3288719405)) (lf 9076870068535266394278) (lf 3391859) (lf 927853684028194892))) (node (node (node (lf 1646761) (lf 1144039658134208556) (lf 1646761) (lf 1646761)) (node (lf 8389107741) (lf 11811971120) (lf 8389107741) (lf 8389107741)) (lf 2007219) (lf 125353251864630)) (node (node (lf 5972893719) (lf 1135024762163740726) (lf 5972893719) (lf 5972893719)) (node (lf 4899528773) (lf 792714903646765076) (lf 4899528773) (lf 4899528773)) (lf 3260675) (lf 116558836432924)) (node (node (lf 3288670247) (lf 1144026463994773580) (lf 3288670247) (lf 3288670247)) (lf 14430036119) (lf 3342663) (lf 126450683035676)) (node (node (lf 3959857203) (lf 124803965255692) (lf 3959857203) (lf 3959857203)) (lf 128108407095464) (lf 3416479) (lf 116558836662356)))) (node (node (node (node (lf 155659) (lf 1144052854421438588) (lf 155659) (lf 155659)) (node (lf 9002857885867424759956) (lf 124804502126612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1941613) (lf 125353251864604)) (node (node (lf 112159850864772) (lf 9371972905825460846638) (lf 112159850864772) (lf 112159850864772)) (node (lf 105015911243935) (lf 127558583386192) (lf 105015911243935) (lf 105015911243935)) (lf 16980549845) (lf 113258624057422)) (node (node (lf 102265185853586) (lf 8486430117691059191866) (lf 102265185853586) (lf 102265185853586)) (node (lf 12249124497688531386380) (lf 655392) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3277079) (lf 954858784151683100)) (node (node (lf 3959775267) (lf 9372081009808703979598) (lf 3959775267) (lf 3959775267)) (lf 1695903) (lf 3391835) (lf 139648580960300))) (node (node (node (lf 172037) (lf 963882476215304236) (lf 172037) (lf 172037)) (node (lf 101716906541208) (lf 828747000475746330) (lf 101716906541208) (lf 101716906541208)) (lf 7584211023) (lf 8926216236)) (node (node (lf 5436219409) (lf 963869283820683316) (lf 5436219409) (lf 5436219409)) (node (lf 1441185969646010400) (lf 8560081960708442816524) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 7852597337) (lf 7516930053)) (node (node (lf 10671579279) (lf 1026922976333479994) (lf 10671579279) (lf 10671579279)) (node (lf 12396716465226405969936) (lf 103365904662576) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3522861) (lf 7516635164)) (node (node (lf 26941189316623) (lf 9372081013107238862932) (lf 26941189316623) (lf 26941189316623)) (lf 9003074085041039229124) (lf 3342697) (lf 10603937846))) (node (node (node (lf 79791760605869320014184452) (lf 117653784674348) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4094124077) (lf 90166597910564) (lf 4094124077) (lf 4094124077)) (lf 13577312605488510795824) (lf 1144009971790233646)) (node (node (lf 83418980840616371656237060) (lf 113255738097718) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8412670172895966150788) (lf 91268994875406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1711436586065690684) (lf 126452897808486)) (node (node (lf 1026913085091496068) (lf 9298086866831360507980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12544308436063486623812) (lf 720976) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3506491) (lf 1135020364117164060)) (node (node (lf 7583703087) (lf 1144052852273938522) (lf 7583703087) (lf 7583703087)) (lf 62129454243941) (lf 3539315) (lf 112160790151244))) (node (node (node (lf 1812045835) (lf 1026916379263418414) (lf 1812045835) (lf 1812045835)) (node (lf 68723570745373) (lf 855785090914435128) (lf 68723570745373) (lf 68723570745373)) (lf 1859795) (lf 139646432886791)) (node (node (lf 3825475609) (lf 138546787336246) (lf 3825475609) (lf 3825475609)) (node (lf 5973286981) (lf 103364025614356) (lf 5973286981) (lf 5973286981)) (lf 3547567) (lf 10604118044)) (node (node (lf 3825541157) (lf 8412670173988967317582) (lf 3825541157) (lf 3825541157)) (lf 5973385289) (lf 3490125) (lf 1035953265466703900)) (node (node (lf 12550840499) (lf 1022418279878557708) (lf 12550840499) (lf 12550840499)) (lf 892971) (lf 3539325) (lf 1026938373388664918)))) (node (node (node (node (lf 1204357) (lf 927840484519739436) (lf 1204357) (lf 1204357)) (node (lf 31339772796951) (lf 1022420479438716948) (lf 31339772796951) (lf 31339772796951)) (lf 7584194605) (lf 112160790323276)) (node (node (lf 113811198828687) (lf 7896125296833490157620) (lf 113811198828687) (lf 113811198828687)) (node (lf 139650796044446) (lf 1859672) (lf 139650796044446) (lf 139650796044446)) (lf 16443416757) (lf 1026937272199315540)) (node (node (lf 18143888236557) (lf 7896161328929044070458) (lf 18143888236557) (lf 18143888236557)) (node (lf 1695823) (lf 6936768495413189017636) (lf 1695823) (lf 1695823)) (lf 3375389) (lf 95665028186140)) (node (node (lf 12550758539) (lf 9298122900026426048596) (lf 12550758539) (lf 12550758539)) (lf 17114456223) (lf 3539291) (lf 1026916383156109358))) (node (node (node (lf 1220741) (lf 954876376337989676) (lf 1220741) (lf 1220741)) (node (lf 32439015923739) (lf 124804905173018) (lf 32439015923739) (lf 32439015923739)) (lf 8523735119) (lf 138547391594540)) (node (node (lf 1812111379) (lf 1135006070466101300) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 101164465455116) (lf 13356277955) (lf 13356277955)) (lf 1693418338862694456) (lf 138547525812314)) (node (node (lf 2214830097) (lf 1144016568389943354) (lf 2214830097) (lf 2214830097)) (node (lf 5704933395) (lf 11811881008) (lf 5704933395) (lf 5704933395)) (lf 3227955) (lf 954865381221548060)) (node (node (lf 105015240155303) (lf 1144031961552732246) (lf 105015240155303) (lf 105015240155303)) (lf 9003074083391570215076) (lf 3285391) (lf 918836589168787514))) (node (node (node (lf 1253509) (lf 125351037190188) (lf 1253509) (lf 1253509)) (node (lf 33539064438813) (lf 1022424878693253158) (lf 33539064438813) (lf 33539064438813)) (lf 974947) (lf 1026919680013271092)) (node (node (lf 954862087250813060) (lf 1144027563506122806) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 56630687948871) (lf 107761669537806) (lf 56630687948871) (lf 56630687948871)) (lf 1139548161054703804) (lf 1144052852743716988)) (node (node (lf 30239724199971) (lf 9371900864724097204300) (lf 30239724199971) (lf 30239724199971)) (lf 1098995421161226388) (lf 3408193) (lf 116555749425180)) (node (node (lf 91882494582086001678942224) (lf 9372081021903331885156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7047258185) (lf 3424633) (lf 963883580558852174))) (node (node (node (lf 11476770955) (lf 9371873826633658515502) (lf 11476770955) (lf 11476770955)) (node (lf 16912982202) (lf 1044959920468590648) (lf 16912982202) (lf 16912982202)) (lf 2007157) (lf 1135009369605242938)) (node (node (lf 12416393367) (lf 139646433361974) (lf 12416393367) (lf 12416393367)) (node (lf 13490512069) (lf 96767358402586) (lf 13490512069) (lf 13490512069)) (lf 3227913) (lf 98959536521244)) (node (node (lf 7046897705) (lf 963883575995449422) (lf 7046897705) (lf 7046897705)) (lf 1558312547387064346) (lf 3342673) (lf 138546787516444)) (node (node (lf 31339638464533) (lf 1044959917515800588) (lf 31339638464533) (lf 31339638464533)) (lf 811083) (lf 3441023) (lf 125354929586266)))) (node (node (node (node (lf 1335435) (lf 6040240172) (lf 1335435) (lf 1335435)) (node (lf 93696104730988573316399126) (lf 1044959918052671508) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8389501005) (lf 138549069316101)) (node (node (lf 1140973581) (lf 7896134304032744914996) (lf 1140973581) (lf 1140973581)) (node (lf 4228325409) (lf 84671790792716) (lf 4228325409) (lf 4228325409)) (lf 974903) (lf 1144030862511161428)) (node (node (lf 18143888187405) (lf 954865383100809274) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364581849158054887438) (lf 855774094523088932) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 3244321) (lf 954862082686615580)) (node (node (lf 90671650296583557193433100) (lf 1135023662652145748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1876195) (lf 3391845) (lf 954862087652933684))) (node (node (node (lf 188423) (lf 1135020364117164076) (lf 188423) (lf 188423)) (node (lf 94905178115550791936065562) (lf 124806381305888) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16040911055) (lf 918829990421299246)) (node (node (lf 10134659219) (lf 1144013269855240244) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 9395961868) (lf 55531042054213) (lf 55531042054213)) (lf 1007707) (lf 125351842578439)) (node (node (lf 11208532131) (lf 9371981919621785370682) (lf 11208532131) (lf 11208532131)) (node (lf 14430134467) (lf 103366441533496) (lf 14430134467) (lf 14430134467)) (lf 3473717) (lf 927853678659469340)) (node (node (lf 8781505959783715651726) (lf 1144031961552912470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 108203214782563847118798886) (lf 3457393) (lf 1035930179480633402))) (node (node (node (lf 1384593) (lf 139646433181740) (lf 1384593) (lf 1384593)) (node (lf 4094074909) (lf 1044959919260631078) (lf 4094074909) (lf 4094074909)) (lf 679987) (lf 102263507337270)) (node (node (lf 963853893275631750) (lf 1144030862041055286) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 127008023109831) (lf 84672327663636) (lf 127008023109831) (lf 127008023109831)) (lf 1720444884832075838) (lf 10603642908)) (node (node (lf 8486285992611741450374) (lf 1135019264605634636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12618104419557713788998) (lf 3227973) (lf 117655261069340)) (node (node (lf 97318457376912) (lf 1022395190134030348) (lf 97318457376912) (lf 97318457376912)) (lf 128108541542600) (lf 3187075) (lf 1144027565653999694))) (node (node (node (lf 7453250302387237781643) (lf 963865983809404974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228341807) (lf 15235252284) (lf 4228341807) (lf 4228341807)) (lf 958517) (lf 112159112249420)) (node (node (lf 50029725442067) (lf 7896125300132025040954) (lf 50029725442067) (lf 50029725442067)) (node (lf 6107537483) (lf 10335420442) (lf 6107537483) (lf 6107537483)) (lf 3195149) (lf 7516553244)) (node (node (lf 15637749927) (lf 113257214591054) (lf 15637749927) (lf 15637749927)) (lf 2072789) (lf 3490133) (lf 98966650126380)) (node (node (lf 103916265447589) (lf 124804099473422) (lf 103916265447589) (lf 103916265447589)) (lf 1958125) (lf 10604290076) (lf 139648580960346))))) (node (node (node (node (node (lf 548869) (lf 1135033560538775654) (lf 548869) (lf 548869)) (node (lf 134702859460757) (lf 16845488142) (lf 134702859460757) (lf 134702859460757)) (lf 1859787) (lf 8925921308)) (node (node (lf 79174300680324) (lf 1135002771931217966) (lf 79174300680324) (lf 79174300680324)) (node (lf 69823216705591) (lf 1044959921408114758) (lf 69823216705591) (lf 69823216705591)) (lf 7852564533) (lf 1144026464464650316)) (node (node (lf 102815008776339) (lf 7896134307331279798330) (lf 102815008776339) (lf 102815008776339)) (node (lf 44535388921869) (lf 846777889042399264) (lf 44535388921869) (lf 44535388921869)) (lf 3277077) (lf 837765192095219740)) (node (node (lf 3154485291) (lf 1035941171509903438) (lf 3154485291) (lf 3154485291)) (lf 2089175) (lf 3227993) (lf 10603937836))) (node (node (node (lf 7158066364012550996100) (lf 1026922976333217836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 466997) (lf 1044959918186889238) (lf 466997) (lf 466997)) (lf 16980484301) (lf 98964972404780)) (node (node (lf 5435957261) (lf 7896161325630509187124) (lf 5435957261) (lf 5435957261)) (node (lf 3825606689) (lf 6789140486433576091660) (lf 3825606689) (lf 3825606689)) (lf 7986667575) (lf 1135024762768031830)) (node (node (lf 10478020867438799962124) (lf 963872582355566650) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12396576851988690042896) (lf 828759093828583472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3375405) (lf 116553870131228)) (node (node (lf 1433647) (lf 1035944470044786772) (lf 1433647) (lf 1433647)) (lf 107598678076773038304280644) (lf 3424615) (lf 112160789856310))) (node (node (node (lf 1368199) (lf 116555749425196) (lf 1368199) (lf 1368199)) (node (lf 9224227823600260169882) (lf 1859616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 62129454063665) (lf 1035923580733145134)) (node (node (lf 46732801187861) (lf 102262098051126) (lf 46732801187861) (lf 46732801187861)) (node (lf 7822338331541218279556) (lf 738668409583337486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1711436586065756268) (lf 1144039658134208519)) (node (node (lf 88253503491431971867082756) (lf 7896134317226884448332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933972369429) (lf 127556100358206) (lf 48933972369429) (lf 48933972369429)) (lf 3391803) (lf 1144026463994478620)) (node (node (lf 62125695688749) (lf 1135033558256894042) (lf 62125695688749) (lf 62125695688749)) (lf 9076843046387410583718) (lf 3424627) (lf 954875281792467020))) (node (node (node (lf 7379454317793767374980) (lf 139646433361964) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538661785629) (lf 15235153968) (lf 33538661785629) (lf 33538661785629)) (lf 2023651) (lf 8926396470)) (node (node (lf 2214797333) (lf 1144031961552699446) (lf 2214797333) (lf 2214797333)) (node (lf 5436416071) (lf 96766955749396) (lf 5436416071) (lf 5436416071)) (lf 3416479) (lf 117658348077084)) (node (node (lf 3825541159) (lf 9372081008709192351820) (lf 3825541159) (lf 3825541159)) (lf 135804116066455) (lf 3375437) (lf 7516930076)) (node (node (lf 3959873587) (lf 1022407284762116108) (lf 3959873587) (lf 3959873587)) (lf 909421) (lf 3441021) (lf 1135023664934125652)))) (node (node (node (node (lf 548875) (lf 95663551791148) (lf 548875) (lf 548875)) (node (lf 9002839869819446395028) (lf 1022413882368851988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7584194661) (lf 8926396444)) (node (node (lf 1171471) (lf 1144009971320356910) (lf 1171471) (lf 1171471)) (node (lf 140200551866543) (lf 1859664) (lf 140200551866543) (lf 140200551866543)) (lf 16980549813) (lf 1144027563506122757)) (node (node (lf 102265185853578) (lf 927843785336537146) (lf 102265185853578) (lf 102265185853578)) (node (lf 12249124496039062568972) (lf 720928) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3326231) (lf 963865983540641820)) (node (node (lf 3959775243) (lf 963886874530332756) (lf 3959775243) (lf 3959775243)) (lf 2089119) (lf 3440987) (lf 95668115259438))) (node (node (node (lf 303109) (lf 112156226453548) (lf 303109) (lf 303109)) (node (lf 12416516248) (lf 1022418280818081818) (lf 12416516248) (lf 12416516248)) (lf 7584210991) (lf 125353251864620)) (node (node (lf 9731956877) (lf 9298122882434240004148) (lf 9731956877) (lf 9731956877)) (node (lf 1441185969645944864) (lf 96766418878476) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 7047159865) (lf 8926396506)) (node (node (lf 12819095707) (lf 1035930175722438714) (lf 12819095707) (lf 12819095707)) (node (lf 5839167571) (lf 104465416306736) (lf 5839167571) (lf 5839167571)) (lf 3457327) (lf 138546787041308)) (node (node (lf 34637904994319) (lf 1026938369496268886) (lf 34637904994319) (lf 34637904994319)) (lf 9003074085041039229092) (lf 3359083) (lf 125354929586230))) (node (node (node (lf 1384583) (lf 1026938369496236076) (lf 1384583) (lf 1384583)) (node (lf 4094124061) (lf 90168208523300) (lf 4094124061) (lf 4094124061)) (lf 974965) (lf 98964972421172)) (node (node (lf 810731505810817156) (lf 1026933971449659446) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8412670172896167501956) (lf 96766553096206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 14020088513050675347516) (lf 1135033558861054054)) (node (node (lf 8412526037914533249156) (lf 9371873843126332932172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12544308436063486623764) (lf 15570108496) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522875) (lf 1144027563506122780)) (node (node (lf 3288702993) (lf 9371981942711529554020) (lf 3288702993) (lf 3288702993)) (lf 7047274597) (lf 3252619) (lf 1135019266887614540))) (node (node (node (lf 1812062219) (lf 7896134300734210031662) (lf 1812062219) (lf 1812062219)) (node (lf 139100906021045) (lf 1022425979412856888) (lf 139100906021045) (lf 139100906021045)) (lf 1859763) (lf 954865384510095418)) (node (node (lf 5972959257) (lf 139646433181750) (lf 5972959257) (lf 5972959257)) (node (lf 5973352521) (lf 8560172037099036901396) (lf 5973352521) (lf 5973352521)) (lf 3383707) (lf 138549069316124)) (node (node (lf 7046766629) (lf 954876378217087054) (lf 7046766629) (lf 7046766629)) (lf 5973385241) (lf 3440975) (lf 125351842578460)) (node (node (lf 12550824099) (lf 1022425976460066828) (lf 12550824099) (lf 12550824099)) (lf 909411) (lf 3359103) (lf 117658348290134)))) (node (node (node (node (lf 1335429) (lf 98962086723628) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123407855654) (lf 1022425976996937748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8389501029) (lf 116558836834388)) (node (node (lf 7600770206283894702214) (lf 918833286070501428) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228358201) (lf 15571116136) (lf 4228358201) (lf 4228358201)) (lf 1040503) (lf 1026937269984591879)) (node (node (lf 33537319477275) (lf 954865381624414266) (lf 33537319477275) (lf 33537319477275)) (node (lf 44535523139599) (lf 792723699739787300) (lf 44535523139599) (lf 44535523139599)) (lf 3490077) (lf 1135002771930857500)) (node (node (lf 26941055131685) (lf 9371909876321398472788) (lf 26941055131685) (lf 26941055131685)) (lf 139652339712158) (lf 3318163) (lf 95668115734574))) (node (node (node (lf 1351813) (lf 963883575726948396) (lf 1351813) (lf 1351813)) (node (lf 94905178124558541550665770) (lf 124804905238554) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8523735087) (lf 810743599364210734)) (node (node (lf 3422724115) (lf 1144013269855060020) (lf 3422724115) (lf 3422724115)) (node (lf 14161600707) (lf 103363488743436) (lf 14161600707) (lf 14161600707)) (lf 1693417238545760312) (lf 1035953267547095140)) (node (node (lf 1297054836503805968) (lf 9371972912422530613306) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 6107619411) (lf 127555160834096) (lf 6107619411) (lf 6107619411)) (lf 3375413) (lf 1026922976333217820)) (node (node (lf 97318524477583) (lf 9298185951520720978006) (lf 97318524477583) (lf 97318524477583)) (lf 1892455) (lf 3375473) (lf 954865386187817018))) (node (node (node (lf 1384581) (lf 126450683035692) (lf 1384581) (lf 1384581)) (node (lf 68723570860077) (lf 1022425978204897318) (lf 68723570860077) (lf 68723570860077)) (lf 974931) (lf 98964972896308)) (node (node (lf 10256632912558071889926) (lf 1026937269984591926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 98530627489893313900199942) (lf 108861181181966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1720444884832141422) (lf 1144052852877934716)) (node (node (lf 56628540203047) (lf 963882476483821644) (lf 56628540203047) (lf 56628540203047)) (lf 1761367) (lf 3440961) (lf 1135023662652096540)) (node (node (lf 11879694504) (lf 1135033558256975974) (lf 11879694504) (lf 11879694504)) (lf 7047258153) (lf 3449251) (lf 113260301598798))) (node (node (node (lf 13624254603) (lf 8412670156396781273134) (lf 13624254603) (lf 13624254603)) (node (lf 16912982196) (lf 12348842040) (lf 16912982196) (lf 16912982196)) (lf 1024117) (lf 1144016568860000314)) (node (node (lf 12416393365) (lf 1144052852273938486) (lf 12416393365) (lf 12416393365)) (node (lf 15638012103) (lf 6936804518712649908250) (lf 15638012103) (lf 15638012103)) (lf 3260681) (lf 116553870049308)) (node (node (lf 11342766245) (lf 963883577471844430) (lf 11342766245) (lf 11342766245)) (lf 1558312547386998810) (lf 3375445) (lf 139646433361948)) (node (node (lf 93091568025198314593337380) (lf 15234859020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 811051) (lf 3473791) (lf 126454441230426)))) (node (node (node (node (lf 1597579) (lf 125351036895276) (lf 1597579) (lf 1597579)) (node (lf 1515577) (lf 15234924564) (lf 1515577) (lf 1515577)) (lf 8389500973) (lf 138549069389948)) (node (node (lf 2214731791) (lf 927840485325258804) (lf 2214731791) (lf 2214731791)) (node (lf 4228259873) (lf 792710503452639244) (lf 4228259873) (lf 4228259873)) (lf 8523800679) (lf 1026938371710943318)) (node (node (lf 33537319477269) (lf 9371900854828492554298) (lf 33537319477269) (lf 33537319477269)) (node (lf 12322920481182758551566) (lf 11006509092) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3277089) (lf 1026919677798285340)) (node (node (lf 90673421238059478307651620) (lf 1144030862041104468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1892579) (lf 3424613) (lf 98966650437684))) (node (node (node (lf 319495) (lf 1144027563506122796) (lf 319495) (lf 319495)) (node (lf 94905178124557991190806554) (lf 101161713991712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040911023) (lf 927837189676056622)) (node (node (lf 10403094675) (lf 9372080995515052818484) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 127552744914956) (lf 55531042086981) (lf 55531042086981)) (lf 1007675) (lf 125353386180708)) (node (node (lf 12013838499) (lf 1135009369001164858) (lf 12013838499) (lf 12013838499)) (node (lf 14430134419) (lf 7231979461982978293816) (lf 14430134419) (lf 14430134419)) (lf 3522869) (lf 954875276826345500)) (node (node (lf 8781505959783715618958) (lf 9372081014206750490710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 128108608413863) (lf 3482023) (lf 102265185501242))) (node (node (node (lf 1646737) (lf 1035953265466703916) (lf 1646737) (lf 1646737)) (node (lf 8389107765) (lf 15235072038) (lf 8389107765) (lf 8389107765)) (lf 111830139851395718072385586) (lf 116557158711350)) (node (node (lf 1253401) (lf 117653784674358) (lf 1253401) (lf 1253401)) (node (lf 7896134315035445444742) (lf 9932374036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 14093884496544902529086) (lf 102265185058844)) (node (node (lf 1035920284480454790) (lf 1144026463994593356) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12618104419557713788950) (lf 3162439) (lf 1135024762163740700)) (node (node (lf 11879645328) (lf 1022398488668962828) (lf 11879645328) (lf 11879645328)) (lf 128108541542568) (lf 3219847) (lf 963886879093735508))) (node (node (node (lf 24740957921293) (lf 963865985285799982) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341883) (lf 1044959920871243838) (lf 8523341883) (lf 8523341883)) (lf 8389566565) (lf 1026932871938015237)) (node (node (lf 32437539397643) (lf 918836584605384762) (lf 32437539397643) (lf 32437539397643)) (node (lf 6107553867) (lf 10335485978) (lf 6107553867) (lf 6107553867)) (lf 3244301) (lf 138546786959388)) (node (node (lf 11879653541) (lf 1135020364117262414) (lf 11879653541) (lf 11879653541)) (lf 2072781) (lf 3539285) (lf 10603642924)) (node (node (lf 103916265447573) (lf 78071970005006) (lf 103916265447573) (lf 103916265447573)) (lf 1941731) (lf 95666437472284) (lf 1035953269224816740))))) (node (node (node (node (node (lf 90119) (lf 138549069316208) (lf 90119) (lf 90119)) (node (lf 6936804533563976614036) (lf 1022399588717477908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1859755) (lf 102263507337244)) (node (node (lf 918813498284261508) (lf 8486529190285791756334) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823216705583) (lf 15235334214) (lf 69823216705583) (lf 69823216705583)) (lf 7852433461) (lf 1026933971449659397)) (node (node (lf 102815008776331) (lf 927843783860142138) (lf 102815008776331) (lf 102815008776331)) (node (lf 44535388872717) (lf 12348489760) (lf 44535388872717) (lf 44535388872717)) (lf 3162391) (lf 918829986595848220)) (node (node (lf 3959791659) (lf 1135020364117442638) (lf 3959791659) (lf 3959791659)) (lf 1761439) (lf 3277145) (lf 125354929586220))) (node (node (node (lf 1089541) (lf 1144016568389681196) (lf 1089541) (lf 1089541)) (node (lf 12416614568) (lf 124804904779802) (lf 12416614568) (lf 12416614568)) (lf 7584211047) (lf 8925921324)) (node (node (lf 3288604689) (lf 8412670159695316156468) (lf 3288604689) (lf 3288604689)) (node (lf 11806195463340117327904) (lf 7231862344203410636812) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 17114783975) (lf 1144031961552699399)) (node (node (lf 10478020865789331144716) (lf 9298122885732774887482) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101553901283135817486237712) (lf 8560118009296671146032) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3440941) (lf 6040240156)) (node (node (lf 26941189349415) (lf 1135023662652325972) (lf 26941189349415) (lf 26941189349415)) (lf 107598678076773038304280612) (lf 3457383) (lf 113260301500470))) (node (node (node (lf 1630343) (lf 1135023662652096556) (lf 1630343) (lf 1630343)) (node (lf 1548349) (lf 1022408385884373028) (lf 1548349) (lf 1548349)) (lf 13577312605488510992464) (lf 95666438012974)) (node (node (lf 83417800140907063963435012) (lf 1144026463994478646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8412634141899923931268) (lf 90169483231246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14020088513050675347516) (lf 1144039658738401380)) (node (node (lf 125906229436579) (lf 927853679464792140) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734814781461) (lf 8560181070686570725444) (lf 46734814781461) (lf 46734814781461)) (lf 3440955) (lf 954876376337989660)) (node (node (lf 3288719401) (lf 138546787516506) (lf 3288719401) (lf 3288719401)) (lf 9076870067985174806694) (lf 3473779) (lf 963882481047224396))) (node (node (node (lf 1138699) (lf 1144052852273938476) (lf 1138699) (lf 1138699)) (node (lf 68723570810925) (lf 846777891659677752) (lf 68723570810925) (lf 68723570810925)) (lf 2023603) (lf 138547391594550)) (node (node (lf 3825410069) (lf 125351037190198) (lf 3825410069) (lf 3825410069)) (node (lf 7047028807) (lf 6936804515414115024916) (lf 7047028807) (lf 7047028807)) (lf 3449251) (lf 10603937820)) (node (node (lf 7046766631) (lf 7896161339924160348238) (lf 7046766631) (lf 7046766631)) (lf 1108003719927611542) (lf 3440973) (lf 138546787336220)) (node (node (lf 3691405347) (lf 1022413881831981068) (lf 3691405347) (lf 3691405347)) (lf 893027) (lf 3473789) (lf 1144030864188883028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026916379263352876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857884217955877012) (lf 828743701940862996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389533805) (lf 138547391594524)) (node (node (lf 9961448974183116652550) (lf 9372080992216517935150) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 140200551866527) (lf 127558583386200) (lf 140200551866527) (lf 140200551866527)) (lf 16443547861) (lf 1144027563506122759)) (node (node (lf 102264984453258) (lf 9298086856935755857978) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758931085) (lf 15570108448) (lf 13758931085) (lf 13758931085)) (lf 3162395) (lf 95663551791132)) (node (node (lf 12550791339) (lf 8412679184486756958292) (lf 12550791339) (lf 12550791339)) (lf 14430101663) (lf 3473755) (lf 918829992099020846))) (node (node (node (lf 565253) (lf 1026932871938015276) (lf 565253) (lf 565253)) (node (lf 101716906541208) (lf 1022420479841370138) (lf 101716906541208) (lf 101716906541208)) (lf 8523735143) (lf 125353386082348)) (node (node (lf 11879456911) (lf 9371909858729212428340) (lf 11879456911) (lf 11879456911)) (node (lf 1441184869865881632) (lf 6936804511016068513804) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1693418338862825560) (lf 7516930055)) (node (node (lf 10671546511) (lf 102262098313274) (lf 10671546511) (lf 10671546511)) (node (lf 6107603027) (lf 107763951239216) (lf 6107603027) (lf 6107603027)) (lf 3260721) (lf 139646432886812)) (node (node (lf 34637770743823) (lf 117655261102166) (lf 34637770743823) (lf 34637770743823)) (lf 8707908163813707907236) (lf 3391851) (lf 138549069316150))) (node (node (node (lf 1646727) (lf 117655261069356) (lf 1646727) (lf 1646727)) (node (lf 8389107771) (lf 1044959919126413348) (lf 8389107771) (lf 8389107771)) (lf 958547) (lf 954862085975212084)) (node (node (lf 954846693886673028) (lf 113257214492726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630279) (lf 101164599672846) (lf 1630279) (lf 1630279)) (lf 16980549821) (lf 138547391594608)) (node (node (lf 1026919682161262724) (lf 7896161338824648720460) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12544308434414017740820) (lf 3350935) (lf 963886874261880860)) (node (node (lf 7583703085) (lf 1135032458745348196) (lf 7583703085) (lf 7583703085)) (lf 7584161895) (lf 3375481) (lf 1144026466142371916))) (node (node (node (lf 9597722763) (lf 927837188266770478) (lf 9597722763) (lf 9597722763)) (node (lf 12685099188) (lf 124806918438968) (lf 12685099188) (lf 12685099188)) (lf 1728691) (lf 1026922978548154426)) (node (node (lf 5973155865) (lf 1144039658134208566) (lf 5973155865) (lf 5973155865)) (node (lf 7047094345) (lf 9932832788) (lf 7047094345) (lf 7047094345)) (lf 3178761) (lf 139648580960284)) (node (node (lf 3825606697) (lf 9298113889528636407886) (lf 3825606697) (lf 3825606697)) (lf 12691760790363645214744) (lf 3457359) (lf 1144039658134208540)) (node (node (lf 12550824083) (lf 124803965648908) (lf 12550824083) (lf 12550824083)) (lf 909387) (lf 3383707) (lf 1135024764445753430)))) (node (node (node (node (lf 1597573) (lf 1026919677798285356) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407855638) (lf 124804502519828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693645) (lf 10604290138)) (node (node (lf 7600842263877932630150) (lf 9371864822732938641460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228358193) (lf 6789068428839538032652) (lf 4228358193) (lf 4228358193)) (lf 974951) (lf 116557158940756)) (node (node (lf 15944730714125) (lf 8412670162993851039802) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535523106831) (lf 101166076067876) (lf 44535523106831) (lf 44535523106831)) (lf 3522845) (lf 1144009971319816220)) (node (node (lf 26941055082509) (lf 1026937269984641108) (lf 26941055082509) (lf 26941055082509)) (lf 827491) (lf 3514795) (lf 1135002774213197870))) (node (node (node (lf 1613957) (lf 113255738097708) (lf 1613957) (lf 1613957)) (node (lf 94905178124558541550665754) (lf 1044959918455324698) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449731119) (lf 95666437537838)) (node (node (lf 1812127763) (lf 9371972909123995729972) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 104463000387596) (lf 1613893) (lf 1613893)) (lf 1024123) (lf 1035953267681312868)) (node (node (lf 2885984291) (lf 1035930176393625658) (lf 2885984291) (lf 2885984291)) (node (lf 14430150867) (lf 7231970454783723536440) (lf 14430150867) (lf 14430150867)) (lf 3391797) (lf 102262098051100)) (node (node (lf 7010555477762724118670) (lf 9371972927815693402198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57731273252903) (lf 3408241) (lf 102265185321018))) (node (node (node (lf 1646725) (lf 7516930092) (lf 1646725) (lf 1646725)) (node (lf 68723570860061) (lf 91266109538342) (lf 68723570860061) (lf 68723570860061)) (lf 974899) (lf 1135006071070359604)) (node (node (lf 10256777027746147745798) (lf 116555749425206) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 98531217785703672605851654) (lf 9530179598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 14093884496544902529086) (lf 10603560988)) (node (node (lf 88859811084653856798556166) (lf 9298122895628379537484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 65426915254343) (lf 3522881) (lf 1144030862041055260)) (node (node (lf 97318457376912) (lf 1144040757645934694) (lf 97318457376912) (lf 97318457376912)) (lf 7584161833) (lf 3473785) (lf 113260301779022))) (node (node (node (lf 10403045515) (lf 954858786031042606) (lf 10403045515) (lf 10403045515)) (node (lf 1564735) (lf 15235219512) (lf 1564735) (lf 1564735)) (lf 958565) (lf 927853682350473292)) (node (node (lf 1269787) (lf 7600977394952135344186) (lf 1269787) (lf 1269787)) (node (lf 15638012101) (lf 103364428267546) (lf 15638012101) (lf 15638012101)) (lf 3293449) (lf 6040158236)) (node (node (lf 11879653543) (lf 9298122896727891165262) (lf 11879653543) (lf 11879653543)) (lf 12765696388194831515674) (lf 3424597) (lf 1144052852273938460)) (node (node (lf 93091568025198314593337364) (lf 1022398488803180558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 614443) (lf 3506559) (lf 10604118106)))) (node (node (node (node (lf 1335443) (lf 139646432886828) (lf 1335443) (lf 1335443)) (node (lf 3825655861) (lf 1022418280549646358) (lf 3825655861) (lf 3825655861)) (lf 7315497005) (lf 138549069316103)) (node (node (lf 5435957263) (lf 927840486801653812) (lf 5435957263) (lf 5435957263)) (node (lf 4094107697) (lf 828739301008474124) (lf 4094107697) (lf 4094107697)) (lf 8523800663) (lf 1026938369496236039)) (node (node (lf 33537319477261) (lf 963872580879171642) (lf 33537319477261) (lf 33537319477261)) (node (lf 12322920481182758518798) (lf 6789194543922755797030) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3309861) (lf 98963563118620)) (node (node (lf 90673421238059478307651596) (lf 1026937270790029396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1859779) (lf 3457381) (lf 1026919681690992692))) (node (node (node (lf 581639) (lf 963886874261880876) (lf 581639) (lf 581639)) (node (lf 9224227824150620029098) (lf 124807186710560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 17114718383) (lf 954858787440328750)) (node (node (lf 10403111059) (lf 918836583665713206) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115941660810297348) (lf 81373390077966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2072827) (lf 1135032459349426276)) (node (node (lf 12013854883) (lf 1144016568390123578) (lf 12013854883) (lf 12013854883)) (node (lf 963886882651390098) (lf 104465953177656) (lf 963886882651390098) (lf 963886882651390098)) (lf 3408183) (lf 112156226453532)) (node (node (lf 8781505959233624260750) (lf 1035953265466703962) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135805189808295) (lf 3506545) (lf 1135009371282964538))) (node (node (node (lf 1384601) (lf 125351842578476) (lf 1384601) (lf 1384601)) (node (lf 4094009373) (lf 124806381568048) (lf 4094009373) (lf 4094009373)) (lf 2023669) (lf 117656670355510)) (node (node (lf 2214797335) (lf 1026938369496236086) (lf 2214797335) (lf 2214797335)) (node (lf 8486430125394151096454) (lf 6789140490831622602772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1148555360443678910) (lf 112160789856284)) (node (node (lf 1384489) (lf 8486529206778466173004) (lf 1384489) (lf 1384489)) (lf 103367511405016791359471638) (lf 3227975) (lf 1144031961552699420)) (node (node (lf 1466419) (lf 1022399588180606988) (lf 1466419) (lf 1466419)) (lf 1049465172316979368) (lf 3375485) (lf 116558836482132))) (node (node (node (lf 42334217805837) (lf 9298122879135705120814) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309039) (lf 15235317828) (lf 4228309039) (lf 4228309039)) (lf 8389566549) (lf 1026932874152804428)) (node (node (lf 50031738724379) (lf 8486421110491804434490) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302214667) (lf 127553684439066) (lf 5302214667) (lf 5302214667)) (lf 3244303) (lf 139646432804892)) (node (node (lf 12416524453) (lf 1144027563506221134) (lf 12416524453) (lf 12416524453)) (lf 16980287693) (lf 3359063) (lf 102265185058860)) (node (node (lf 134702859493557) (lf 124804099866638) (lf 134702859493557) (lf 134702859493557)) (lf 1941675) (lf 95666571690012) (lf 125354929684580))))))
set_option maxRecDepth 524288 in
private def p16594 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x165c28a43f98b7a0fe22d5c5bd0b7516a62ea85d28a73175429c45778baa15da2cec5d50b39153e2a785aa8ae7153c2b945638a9e158a2cac5950b51147e2ca851e83d3176c0f444e18bb61382290c5db0a4111762e5845c8a67172422e45318b8e117227cc5c108b907a629881e889ef14cc0f4404b89f2012a278c4f7009513be278804a89c713bc025400f89c6003a11ac4bd046908f625e823c846f12f411b423b897a08ea262c4b70989132e25b84ca86eb12ec1ba437189760dc21b9c4bb06e50dde25d8376874f0e5c1d343a9872e0ea2132c41f04c92fbe058808482eb0e6c0ba4211808e0842049c44101252fb62198b9096df130c5b74b6d82f62db25f5c07101090566022815882b701140ad415d808a0572170c04705c10b7602382dc89bf130426f414b806a052a122c4c304890226018808881a300cc06840cf8066033a066c0330199025e0208096878f0e741e340d98086036206dc04301b502560208094810f00c4043408b8062022a069c03301a50eb61cd83ac87630e6c1d843c5873a0f121e1c39d07850f061ce83c0829300d40a4414d806a05320a7c035029d0b1e01b82c6858b00dc16242cb806e0b2a164c03705910b3601b82cc847f130c11f424189860902121c4c304852d7625b8b5c875f0e6c1d743b387360eca269c4bf09a52f9625b8be4974b01145d244e189c2003a19ecb3506772ccc2568b288327101c0c9819108e20cec19e802497d32c2459d82a516552f9e20c814303392f9625d84b91395133625b84cc97c72d3c2cc452d850e10d425b852c97c311f420a84c7896e131a294c5bd0a512f7e140862697bb0bf45aa4b5196a20aaa264c4b709912d660c48b588bdb2b74551811715e115be19a83728a5b131c29685ec8a8716f42b744cd899a150a5edc5eb09d60aa25d4c4b71752131a2cfc1f50b3e16f429d4bd9830e092c5df4bd783c2087c10a416182c2296a2d2cb670aa115b62d285d50ad92f562de859e812300e404844f38b9a13cc0254bd38652137626e804a979f16742ea85e4836706cc0ad45dd8b06141e2ed85068b87178c2e1845c8a3304d45e785088a07177428144fb8a3213ea2a0c5d50a812f4624285c58baa171422e45378bc614da2c2c5cd0b092f3e2e6851a979b177427d46c7856e0d2a16fc04b05be161a26ec4dd09e516462c284dd8b9a15c21aec6c30d8e0192086cb510551042e24f833506e616442cb854b0bee08e41f884dc81df043400c810a81c30384077835c97972d5423f83e909892f2620e826109952e9e260843f174d15362a685590b252f1e26084a70872137a5e2c4bd050a2ec22f0c5e109bd16062ea8580845310a424f8228978715642a645a78b7a169a5bcc4bd050a2de20d8c1c3036117b62f6854309af12e426b845704692f065b385de977f12f413c8b78975f0b4c1dc4b95975e2e525dec3dd030608ba5ddc07f057a0c32287c5db0a1d2ee628e8bb785be012a5bdc33506b913b627684d48bc3119c11f45b1885213521fcc5b107f1139627285e08b170c8c22544ed897617b42f884ed09ca177c2c58b7b07d2132a5c4c4bb05f6106c5c44bb5831e10222c4c5ef0b112e5625d837506e60fbc5ca44db8972136a5d9c5e10bc6154a5d8c4a109b12ebe25b85ed0be213b427285df0b160dd41b983e9089e13125d6c42903b3128426a41d583b2016c0ea4289886a12e4250828909ad2eae25c84c517532e0424ec4b9093a10bc26b4ba7851a137a0bac17b02ea0eb25d2c39d0742056a114c22909a916b627685ad07f113a627485909747106c5d0c4b9173e13142abc5df09da16242f68556973f0bf421984b9089a113c26a8b6506e12e762f1858a973713545b2cb650b152e660108108972f073c2244b7f96fe17ca5cac45509a92e4e1cf83a100492e4624f84d48ad316f42b44b8f88260c8c17c807f06152e362248b8b8bc2178c2db4b898be213942c585ed09da177c262844f06e12e1e2148b858972135a5c1c39b091210841d641bb8bbe13b42f684d48127024c0c7828b03752e0629685ec96ff17542d24b7d87f2163c2de85b096f712ec1b8844f09912de60f2823489ab12e426a456586e20c2c2b2858896ef17b42b2c5ef0ac92dd62c4852d8bde177a27ac5bd0a590b7e2d984f484230acc16f4207840e118c1084b73808a05dc0d9815896e3140c28cc5dd0a312dbe0f5823e96db0ef417a8b6b808a057401182e08abb2c3c2228b0a810b00c40424007808a001a006c175008a04ec0ae400782ba00540324001801a001c000804b05aa13bc273c5db0ab9133627685df099909960a1826509cd2da625f84210912134a2b3c567099a177c27685430b8208d41fa845c8acf0f9c1f5845d046a17142ea854689cf0af4241807f072e0ea42ce84e70343149c2b381a107ee0c325b3c5ef0a852d9627285f08343107c0d0420f83d6083a1d5c39b0755155e25c843305fa135422a837089d713ac2ab4b6389960fac11a4b61858200925afc39b05860eca5aec481083a099c2634b5b8be215162f18544834301fc0d04b5983c608d22d7c4b90b12162c27684e50bbe17c426283e509a908a61fc85f10bc616ba113c22900be089a5abc47b044a12ca5aac4bb065e0dc25a9c1c3086a0a0c15484d716a315445a7c5ef0bd90f7602c805f03b90f6e1ed806307b9) (q (ReplayFast.packedGroup 6 0x303426a44a3866a1c321ccc39909451c362628b750bc51c0e658870f0e221c3419a83a90e2a103c3818c008e1330645c58b968e071c0c38b870f05fa1c22388c70319811c2e00f81588e0f179c2d584468e070ea438a840f08520ea438a8cb10e06128460b470587a212ba380cbc30bf22e12378c48f16bd16665a78ca887531c14244871109161c2c1be8707057a105c6618397091a1c04658870f09760cbc37883a90b3232d427c46f182861bc265dcb8507e208d265cc5390b5217140fb8345096532ce2588bfd8b5216e20cec1cf03392e5e2098b968e0b1c4c1be8707196210443828b690e220dec1e8870b0e1e0af419782fb074a2ff42cc470589a2091c1be870f196632fc1e88711075a05043788cbb19721c1265dc6f119761c1c17d84bb0822061c37881d5039e067453185ad0a49330e24c84950e1a33061c28716997f32cc37881d5039e2cd2659c37d0e0e1c3c17d837b0e160cbc659858f06e132ce1e4837d0e0e1c3c65986f0997b31e45c24cb38b560bec1238411197232cc3824cbb885232ea659c187039e32cc2248cbb8e2e10ac3844cb984da1c040ea8225039e089c59445a197aa163a2b5c56b0b4132de0f084f8996b07843814cb188ea32c438a470987121c22659c42904fa1522658c47906f61c2a657c5e309d217a42654cad844609e45ec85a58b4a0aa22dfc56b0b7d32ae0e782a8995310a4653c49509a9329606185f4841307ac107820901ea033a2cbc5970b6d322664485f29887103c6214ca187a20e9c65084b099470f441d24ca18b2e17420c9cb4f1709030e2d584488183130c0c940ad81860304238408580de02b404241b9887a06e264fc1ed0322090a64ec51b0269326e07981790455326608d80c88ac702cc08880c88a1b158c2864b8d881e2e3264bc2e709e532562078c9389020974263413d827a0532288c0bd019d142605b810301ae142428844d7969e2d9c26b4c918aa615442a28b4f09ad152625e845307f215242fa84d688a7114c22c8c8f970a2d6c11a4b8d971a1312646c17f0295322e0f0821f03e932262d484b0990f0f945c24c8589361264471456783ca159a641c457046931ee1768a8a80b7016c63d4c8180b601641174c7f866a0cb44ce4c7d81e608b263dc0590459174e17985d298f316a42f9481184c2093c12e881098ef10742654c759352258c45d89d104ca2192639cb81099531c65c084c898df01dc0844c6d815a022a635c435170931a6246826d03d6134c1ff824298cf121c10f8c6583c2318e06281f688cf0a340c78ba708ce0912630c4750991317e1358bf388fe2fca625c41718950cfe0c78244856b0ad419f430d85f60c32289c5890a2516f614685bc98bb02fc06c4c5b892611c262cc07f06190b6e21d84a905b60f0262bc0c50ee931560a18485074d314e24684d298a30fac2634c4f882a107442f4c4d865e0dca625c2bd0751064e0f5819316dd312611184b2988f13145c084d8988b12441d5410b84ae03fc0854c4388ea1312602c481180931061b4834a987f1074135819c987b106c5fa45d5886e175261dc2690902132261cc5a9096530de27c85de986b2dd45a94c33866a0cbc4c84c3183ca08da617c53d08b930b622f846309be100c11f45bd887e063c2de4c2b80ba0b1a614c1c30551309e5ba8374984b098c2654c03865a300a611c24b1843061c11c4c1f8b52151a193c2ef02e6137419345af892a16ba60ec5f109ca131260dc41508fa1312608c32f182116be23a85ae9833107413084c68b5f16bc1b883e907de305e0dd84c4982b121c2e24c1188fe171c2d783710be23042609cb4f06e230461f784d4981f0b3c1ad43fb87920b3c1e0417589d20dca09dc3c1078a0fec21e8175027605622cac4f10b2a0f62606cb81098d04ee09d83ac97832f0411b45798ad215e2605c47d082a163c2748bd50bd20e9c2638141048e081a600c4c50bbe2ff62c4837096ab11d424c8bfd06d22d54167858d18020f02604c17b02b1301e5ce8370980b09a42634c0386d20d6a2bfc57f0b9d30062d483c9095d2f2e2108bca97ff13942e84bfd866a0da45aa835b0b0216325fdc0f501992fe60c7823e97ef2fd41ba45db882e176a5facb75098d2fce20e84c68b8f2e7427285c697e3141c2714bcb89120eaa04ac07701292f2620d84c49763108c24782c307552ebe23a8b6388362d4c5accb7509892d4e19a85ef85f60dc22f1c2fd06e117862bb858c8bb70af41d245d5830a0fe22e9c2b305c117361b484ae8b970bec5aa4229897208a22b2c4bb0ac9159e25b85668b9312dc5b1410b897a042a2e3c4b71795170625c8b528947128c5d745bd898217822ddc4bd16b106ce02281b28adf12e42b745b3896e2f222d1c4b91761166e05881dc847312f411c43a5872e0e92063c02b018d0ee61cc83b8828b00b40a242bf805e0afa040c0290101020e014808281af00ec06b40d580760352047c039011d055e01e8156819700ac06540c98056032216bc03f05ad0b5601f82d485b300fc16c44d9897213621ddc3990775165e2f1859a89f317bc27c457f8bde168a2b0c5ef0afd003e2d9800e8a4716cc291452f8b6614ba2afc5b30ac113de2e684f68ab717342ad45098b9a14222acc5cd0abd14f62ac853c8a57156429545178ab2145a2bdc5970af515ae2cb856a8a2b) (ReplayFast.packedGroup 6 0x51a4e7c9cf079a275219fc28d067d33061978cbe994310346504cbf85f60dda058c0b101151686241840d07a20cbc15e82fb074a16841bb4cb5885a11221d6c5d10a6e07da0a3c4230756051c1d6457f830215fc1624b99803a2e6264cc28b193132ce0258573064932c624c83690965143e12c850e995b0cbc1bb4c5798ae22ea652c323164915fe0c0806305ee05241d643bb892e109c1e783bb0afe12c2651c413033d2ff65cb8bfd0b75327e25d832f0b852d86116820c828f051c5b04181876606040a44c9d831e0a2c1224c8d97220cd460385f0841701c4044420983d6082405e820f191a082a104c1eb0412052c02f817f019e082a64dc3c9089132660c78b6e9813072c60440d98176036264bc3d1080531f62508b4f16ce2e141f88bbe98bb0fc45c24c5b882a11f41d34c5387a216ea627c4190386067c622c113055930f624a84750aa615442728b4f190e131a201c42d080516ee24d85ba840f00d402a803300a608b41034c3996f2327a60ec3d1181b322406d4c098852103406d83d1194930062148259039e068a5fbc25b04b21bd25f5c24f098e177c5b3827d09422efc1f88ad896f3006c00f810896e70bec5fb4b6d88b60dda5b5ccb308912c4e1338185038a2d74295cbe70a5617aa56ccc0d17092b5e110849b09612b0e1268ac2959b103c5664acb881e2b2a16ac03f05a91c0624a8c008acb0bec2b2451989421c02201c40f0805135e12584d6816f02dc28c4081816e0202229c3ed08a52b460f28ad08e2710a4389406d813e01b2048c09f01212b560728c988863103461c439988620e620bec17d02952b4e2078c4e836705dc0d9459b8306166a006c0390019080e179820284230bcc1084701850a1c045bc4ad1830e0a1411a427b8492072c13d4acf84ba072c5ed8c94959b30743894acb981a1c4a2ddc223096109ee13d85a50b752b1e1f48374958709f407f870104710fae1f283eb191d138e17680ab09c52b0624783b0878b12a41e24abf829231140a5409582560252180c0b117d501e603c83009527092c6564a4f85f20c22201c1cb089106f660281e1186d06de0de8403036d290e1c6838507121f4a164c39f07360b22378cb4f17d9143e0a18b12820701a4081450788461bc2081c09b0105040621183ac80db01b40484081822601ac01480a901be00ec27184ef0a0e143c5e680d501ae040c080808101060cd45ec854d0bdd28be2048c9c877b0ef4041451d976e147409a4a2585ee0b22509c30f010d0ace15982f30589158e03580828a33037c28c80d6881300fc64b407581ca158a039c07300ea1022048c3170121032601580c88b77092413d85ba8abf0a440ac44d784fa061c26b41a389420a0410f810d170904a60948c5c8337066c1f581a285ab157c5db800505a9281e1ac8a24940b0a2c084469f80ee2e4a04ec09d13fd03a650580e91485058634f8161149d280e07680e5143103265db850501910206050806b01011dc607880bb019d1a7e0b68167148d1a5634a811d022a282234aca13022228ba301c0a1015227ba100c351061e0b2a0a6c201029918060c1822c8bff28541ac8a068bfb0ce454a45dd80c2177219cc39b073a0ce22eec063045d148606b85dd06dd13ee05e80d086730ce41e783d10ed50efe08980a100d602041dec4fb026905361cd83a102990d9600c808686c7037c06b4361952a2a4c2568a7686730e6c1ce8771079a1db217ac39b073a0f6a170ca7f06922a4a032c6010c06019216fc5fd0bfe01920bcc03302f10ad607a80d2854b17c411bc545046d07e653982a514c105ee29084e2829b05fc0a64179817a01c45c9413f85fa0dd206dc42909b5003601d800d158102b616f836e801b02b401e8acb19362b3c01f8ad503f200f4565803f15aa2814501817902ba007c09f800d06c22dac06d400d807e2b5401e8acb02f22b5c056800d091e326c56784ad15b20bd41ef417995ae00f45658179159e05ec1b240ad807e2b541b1803d159600fc56a80ad01e62dac56781f9877a2b5a056c1f9001a124c01e8acb007e2b545028a03015907e60fc803f15aa0bcc030800d09260d4c19b833901b507e6030800d092600fc56a8a05140602ec15a8acf03f22b0a15ac00d00c60184249869e84070acc164400d807e2b541b1803d159600fc56a8b6d15b22b5c006806100c612b41168ace801b2b5c01f8ad5007a2b2c5b68ad9001a036c07982b4801b003401080bb157e0b8424882c915a60d2434a84ad07462b3c1018ac685c300f45658c9b056902b606d8021015a0efc170469f807a2b2c01f8ad5140a280c34f815d003e04fc561c36101b51a7e56b803d159600fc56a83bd877a0d962568ad8801b003456142b5895a2b3a006c03d159600fc56a8a0514061a7c1b0800d077e02b415a847086c30d841b284708d3f00f4565869f027e2b3463e8ace959b0a9414d8acd16e62b4234fc17702f22b341528ace801b2b5c01e8acb007e2b542e98ad3001a2db456383b115b20e8c34a83690d3d2dae030805f16d508fe0bc815c832307b40c8823e878f0f1c60483c083030ecc0c083aa987311dc6514c17866a0dda600c2810b46088c61c85f296bf08fc12384c88e2712845c247038e061c4a38bc39d09521c5a5a9c26d18a51c5e19b8c5a8e2b0ddc27485f717d91c4661e8b528e1f))) (q (q (ReplayFast.packedGroup 6 0x9ca14ecbc30bf2152c2748335053a2e1222ec49b08ea0faa1b1c37b06c50f0e1e7839886c7117412382850786211437a80db0be215141b18c308a3303fc618436381fe21020e9c363014e074a22ec24715a22f0c2fc8bc488a70bec20f8c58885f03fc65f43c388f2091c142849b03ca0f0c1118c7d08ba114c2a885cf06660cbc196854105560aa462485bb042e08540b180a706d60f242178a93092e212c16d8854885f00ec06f86ab17e10f0e23c8247050a126c0f2822318fa117414384530b9e0cbc19685410b7608541e48151085e215c406884b092e0f0c42a442f84460a140f2849b08a6150410a8151050e2a4c0c38519085e10cc4c28975078621ba137c23104dd345e219889e9a2b0a146188ad101fe2162668c4331709311621a8c4487d7079414283ea878712a421e83c2988b10cc43844e38892111c27184ae8a5b11e462245098b5211e41cb850883270cbc0c942b388f20aca284c5090b8904ee254813a87db2e0460d41938a5a0f9c1f6819309892b2e2148aca83eb14e40fa4c6f88f23342095c12b18dd319620784c4986f0e5c61b8c1a85670884632413b87560acc09d4d119a22036a628c1870a310fee17c844707f60c6211ac54509ca314411a4acd88522b32284c47907a214225b7ca75196d0ffe1368b6f07fe2d4a296c4b70b8617142f885e50a59344e2b78b6517210306246826d018133262148b9097d712ec26a85f317d617c2647c253030e104c6644c45865a3112143c287086a062464745e1869a17841b84d1187a20e5c24a84b908f217d42f98bd50b5214242e24c87886e0be42d645a585fa1692296cc870989095612a8187083a14b2687c5e9187534365ac8bdc9a17095c2644d0989320da419685810b520d6c1fd859e97e709545f94bb389ae14922bdc225092a1702078cbb30af5036607880d89a0f0a0c6354cab99561792682c49517372e6c2e54be381b62f8c66c421983ca09e4111849b08f2116429f85530ba208625f5cc1f0b89117625c845c87d70fac5f54cbb865a32ea67fc24d08f20cbc67f4c2988f230a265dcd0508b312f42a284588327064c2ef4cb984c613222e0c2590b810fd65b285e2849309f424a84b9044a078c12483f51972114e2a3845288bb0fd422e85c51786114e2f98cba87eb0fd42294c71886a0a0c1318c7117092ed620e826115b11306260843f176934162e88cb09a07072c5c6415788f209e40ab4d019972179267fc0ff0479115e196836908ad116622c85c298530cbc2b345d986d231222bec223185115ee1308c2884330aac10c82a88a7b13245ff8c4888af11e411280c504b60d342be857b0a7a176422b4c1f87e6301a11ec4bd093609e40f2823c861b307c186445788ae12ca67ec58f0b2614a428b8bc30249307e60f8c4899f733ec6244cf1844a33c267dccb70b9d33e61468bf8996f126c65b4cb588720f0206bc1cb1969003e00780d68767122421083b299eb072c67a427b844a09ea67bc58d0b9533d6216844a99e700dc01a83b299e3096428946c788f215dc2d484b509660f2422a86c70755312624d8c4899a30cb46684cef824a207a285c2790a1531161b4859f188a0d2a2b3c24f04f2159a676c53d0bd530a613f8c2899d709741318720977306140e18cc480e701cc0444219814e126c65884b1096602dc178817106da086409a803d1771337e5ba8c1a9993332411d445987ea116411a4241848a09040f58274949f0af45274c4587920adc1d54bbf81ee333a297c0e70699142e2f584eb0bbe2d9c2f285a90a82093c23f8223093607940c685bb17b20c3410b8215196212cc15582a901f2038c06b81670266074e0e9852f0a15169621b83f88a4703fc6674509895e0d0c21843d7830e073c6118c45194507465b38589065e03fc66f418b82220d320abc223093607941868bbf0b76074465882ab092e085c2d2821503160f5c07c813101ae055c291850a83a3088c24d81e504f20c3465882ab0552085c0e880b6831b177c5b385e50b521504111849b03ca0c345df8cb10966085c0c6836d0a11159e24d856699d332ac2f284c899cf088c6584ce5844a32c2655c49b1955338e17d830a9957078465c4c6584ba31920f3cc19176632aa0bdc2170432079c01e817b02ad0ef603580a102260ef25b8cb710269125e1e7849709610ebe21183ae99570984655417582ea152a2b5c0ff049a15aa670c323149d15ae18688f4853b0fbc1bb4125849a061c662824d00fe308c14e8124861b09e4618400f801e142a160c56b061908e607f85cd0a9a08e2011c023058206022cfc4790b3d0eb606283ad1961337e1bb8cdd87ee08e2658c479196131061968c4099b710ac66b4cd9857a10c22e6c0ff1981167e24c85cc88af115c0fb45138826050c1e88ca1074e115c2cf41279982144c0934cd78646111a2cbc42b07a2103415e83230862165c2234cd58b120dda11ecc31047a151c5fec37707e61712300c3dd0c01109e21383cf17f92fc65f883628b4b06240e585a50469334e21c84a7078533461b4834c847b12f42c685930b8a2f0c1fa823c997311e465c4ccf865e2752549c1cf15250c16182844a999b16a42dd4ccb849a092c37e4cc988b20fe2663c5bb11e9331603f841f033d330e07a851093ab0bf41bb458b8856162a1ddc22302ab05541dd41478922) (ReplayFast.packedGroup 6 0xa441418bb50df10a460478155092a14dc2398c7082ab0554248829106d226dc1c38802852311cc248853702aa152c2f285a9189223ba0e8ccb90ec10556047849108e607441c687ad044605543ff41d1871a1ff2047c491011e07444458491071a1e4a0e8c1d1011e12442398291139a23bc431842713a10a4622f843f09bd0746248808f03a2117414884910acd0746146828b1005023e2a8855304ee14dc2488473093a1abc186808f0a16095c2ef8b4f03a21b1a357c735001e1ca224ec2770a6e1244239828b0d5e1dac394849d044617cc2d484970ed91abe23987fd061b0c3424e45538aa214dc248847308c61abc2a986f112562fe412384c90bbe2d3c36346f18a6e12442a986c70be2139428587608d8f12744df46af892a14dc2488c110502239a355c909001e23322edc2811199159e3dc800f0f59154e24a8c110a6d154629b8491110e15442398bab081e22222a8c491050221aa2a5ccb90edd151e21984d48a6f1244246853713a620041c58387138226040fa89b48a6f1234248838d100114c637885ce89f312546448ca888bb23bc00789348783267c1e689a4877b269c1e889a0875b179c2d58402875716a42dd88d88723088c46c430d970232e2166c41b08aa11345ac85ee85832e2c67a408f8f760e2c047892c83cb0bec646408f811e0bf4485408f811e248c1c6838b127607944854231883e01fc2b2421b839e148210bc4e5183507d617e81e588663232047c1e5072224ec496808f03ea24e45d1837911fd07d61bd808f925a24640f283911276023c5ee84e90bee329a0f2c38f121506360e58185194504ce1318c72811f24dc2148391127501a6034808e803b00f45db401b844e088c23c818d03ca04cc1e485bb0bae2f541be872110320d0444b807f066222dc21084891566022400e801b0afd068619882bd058104ce0f2818d0266089c1118b411032091c111821703ea108424488bb079e22e41be83ab056e1c841a088970276068445783690d8d068603f841f0341085e0a08b8303eb22dc1e888ba83cb0634099824708f2089c11181e103ca0f2410b81f519161bfc0a0814317061dba10bc1e108f2088c24d853514f229d427c832f08ba03f20f2c4790b76174429b822303c207d424d8a7503c908561a084bb065e085c27c80d301a213ec5158a3d00b20064089808713d10636099824708f2088c24d8215043607840c683ad0eed063625b818c843711e445e872119622ffc65c4215842a22bc1c387a2842b08540f08133048e11e4113822309760cbc10d877703ea2dbc29a421b897611e41118a7519d1085e19784bb018a07d45078c2e842b04cc123822708f2088c4e5876917ca32e453a8caa826704cc11382231676085412e825b0eed08560998ceb117904ce0998721044e088c59d825f103107d612d8c6282670784099830308f20d04113822316d207d412d80c514d2299c6318ae70a6a034c06884fb196e2ce4582806100b2006457a834302260b340438ab083eb078424d876916d211e43b78397065e12ec2988bd50782050c37f413382660df43a241e5993e1da2099c22702660df444b413388f20d04111825b03c203145348ae714ce318c06980d109f614d459c8b0500b2037400c8af5196e0ef41a1813314262cda0bac01900b20332099caaf022a2a7a071cb5d04ce050c0fa85e481bf0cd42f1400381f208c42a980df0006113c13c851901fe05d2001c00301bf03e44e48a9310b5000e111827903ca003c25e849b0a3203fc2a3854b16ce0c342a085a909d2154410d8217042a16ec15580df05e2059c0998003066a2ff2001c0e3000602b22a9c0f90eea2a4c37f4231849a08c229fc3c902a5142e23f8d0a88b3097c5dc40238846008a20cc28318110f062418c4a866711fc5e443318906176a11ec41918a906f624081bc846b0f241e683c113ad08662538cb4831b0da419684791962174454885c282af129c6078cb481fb0cbc19689b2816f10846794049856e0f245e5400f8dfa01240f2849b044609e405b8459047a11e42a98567099208d410c815706660cc40c6850b0a7e174407e86ab0d5e003a37ec24f049a116411e858b871a1bb22a9c38d0ff11486208858a82af09e423c81e502ad116611e827908f203e40f28459139627241278157899208d42ef853f0aa617445b3815688b308f407c8c2919fe1dda11ec1e50936088c13c823d08b2148405b8385071a1fa2290c24d04961bda22cc1e50936088c13c80f9047a116405b89b308bb0e1c3fd44598496216a11ec47901f2126c0f28cff0092091c125823116d214842e88c9f072e0e343744049865e33fc13c822308f2126c0f280488463092c37f4219849e2f0426441d3849a093c3bb40b788f232ea024c459047a14fc2a985d10432085c1558cb1009202da07ccbc5046217cc2f885a90a8a11745ec86fd01f22da438240f98be6150414281e50936088c10a85a90dfa11e42dd81671962085c2f8854517b217e4275824d050e30c415482ab02ae03e40e9470588f2148237ec5f10a8a2f6422e828506f61bd428c88408a431be462986fa88bb1484127845c8a4317c42a28bd91996345437e4519849a1462071c0e30a41086e01e803b0435054e23d8ad6801f126c10a82170966054c071800e87eb11dc382436387ea3342118c3630462)) (q (ReplayFast.packedGroup 6 0xdac0b4c0090926118c19f80f7070a0e241ba837305fa0cd44b34145881a098c1c48be1108225a42f381cf027310ac06140098012124c1868757091a26ac11a808f08e6098c5f085e50b5216ec46d40b988560e3a004c0b9061a1234004880a826f0e9c0ca84488013023c60d80090936085c004849b046a17942d4859f026e04e41c1842b061a234a09cc30d11c904de2f385ab046a023c20a81e90892111c0558bd518b605a4004849b08aa11cc1d282bb005a17942d485df0aee12dc05c830d072e07c40b5862109e2147c09b85ad05fa04e209bc169032a04dc0a241e98012126c22a82350bca16a42bb85e70b562f54186808f08e605ac33584150892111c0558c5b02d20e9415d802d03d232ca0b5c36d0a5e12d209cc30d11d900260478415046a11cc2f38bd5074a0ae415d8c5b005a17942d4859f0b56177c0f484b701720c341cb81f1095e12c41b6834302d630dc09c833104662e3422380ab00120bfc19283330ae21a9c279400998b604e40b5802d001213c428f8b9702890cce1c1833285ff12bc1b684b70c42111c055802d09c613c4270851f05fe05140ca85ac86670c9434784dc846717942d4823508e616ec119433181720c344044233846a17942d4859f061a085c21588d30706239210bc30d11e507a61998330817308d4186808f091a11cc05c835f0b7623ca05cc43b011e085c047843b0676023c21d8c1b08e6023c11a843b082a16741d38431005e0fc425b830d072e179c2ef858909ee1424258813902d616ec047843b082a12dc11a830d072e07c4239866b11da02e41c588d2817312bc1b685ab08560bf466784e307f202e411981e889ef179c2d584b709360e0c46988ed08560bf422483f9032a207a1f8c30d07e2023c21d88e5046a11cc24ecc1b199a17921afc5d109ca0d7a21dc30d091a1274047848d061a2764206823509ee16e406b843b111d13de11a830d091a11cc2d48cc688771234186823508e6118c47a89cb0b7617445ce843a87e308d4186808f091a118c2cf85d70ba216ac5ce84e506be10341f888f5001e250406b888f139610ee1c58c9d177e262a1f8c08f046a167c10bc2170ba10d7e60d89d8846b023c1e8830d092626a427b808f09260f4418689a907e22724231823513120d7c66780f71012306c2f382fd082a12dc1cb8c9d10ca1754446435f811e337c1f84235811e0f44186845f079a275c21d8235059e0f2416d89bb0932124c4d4836907e2272419784b708e6306c61b85e50b0216a41af8cb1042623ca27bc8f3001e24fa26fc499180512764a0800f11e90fc6186848d011e0f444ec43ed801e231a1eac00f0f490ef607c88c8872310a424a85e70bca177c2d585a9169e1124258829901b50cce5e78332871f0f4466b436b8b7621a2186c38f011e105424a847306d60e3c047830d07da32a2186c30d0926235a0b5c3d502d6316a186c495071e0ef426a843307223044186838b11950ef604783ed071d0e461f8838f861a0e1c0478473071e0a041c8870106d212541118c1d091a26e21c7c391061a023c246838f084e23c21c7c49506d20e2c47188d10a8e17c45ce838f11a22f744754391892212342498473077a269c1c884f888bb03e4475443d8b12304a1f8c08f08e6105424a836b8502311a186c45d07e2127421e830d011e123423985f1173a3134197837107de0fa41cb8495097217cc2e280b917ba172c2d485f50b562f540f8880707a2109c2238449074e0dac0558325027215c462984f6893b10f4047848d08e611742f985a9138e314c475445d887a125426c848d05021eba21ec473011e0fc424a8c11082a311c14087aa861b1254047843d061a2f842ef8b4f04fa1362186c0f9061910f612780f9091a093439643f1892612343f28495011e11cc20a8c4705020fc2213c495195231e41fa43f189261ea219dc5e518350c3624687ae85830a042d141d189b613641f88c82838f0a0456640f1811e10542398d0c81270b045e4408f8922023c24984730a6e024c43a88d50446210c0788c1882ab2dd465c40938926124404788d5132e124404784930fc2023c29b84910926024c1c689a2812703e448b8c99048e088c1408c3d10860aa420e81c11742024c4b5408f82aa125429b8c11038e177c5a7808f02aa12542488d071105071e0aa84950a6e12442398cb918221d82047c5370922071c0c7808f03a20a2c2398cb90dd1074629b847308c62d7a047c4910a6e023c0aa85df169e179421e849508be304468484d509b210cc2ed83831359071e047843d02aa1254248845f03a217942ef8d09169e135421981c707061aaa0e8c155092a14dc6088491125614dc007850b09221ca20aac155070a117c04784390a6e1244239830d135a34242f281d0861b05541c68385011e10e429b84910fd611cc22f8b551a120fa4148c5e5098907260c58c4c838f248400788de82ab1244477822308ba055413b86c10d8a023c1da853708e60a44145888b0ede32e413185e50bd616a427585bb18920aa41b5836d039607240e385948523124440141558922200c248845d0a6e12443b7847308c6218c60c826b0bbe16240aa81ff0522327407b8c4d13850a464318c190bce10742d588631116070c4e881d50676035a0aac86317f2222c0e181d51655023e0478537092211cc0aa8495086a) (ReplayFast.packedGroup 6 0x2914037c099013a180c0378a1280d703b41b7858309ce01ac05480a7013a2a0452f82d902ee0eda035c36f0b0e074416a8a80808301ac53f4039948a03b453f839b073a0e7c54580a90072084417985d304060c4c163835506820c0c0e84039948a2a2c05480ed07a62a1401f803913e600a405e851c80732a1401f8a4514fe2a2c05480ed07a60e6c1cf8201061e286c165802b068201d200eca7f07a629141cd839f085a010400e8039151e2a2c4f980a904020c3c50d82cb058e00ac1a082f3150a00fc03ac0ad09de0e9428180bf00ea28da01cca7f00820074522842d07a60e6c1cf815d06820d4401c8a7114de27ac50880a9061e00ac16382f314da00fc05684ef06b2140c50f8075017e28b201cca7f02ba0d440fc8041003a291421683d3007229fc1a88341148a12b454480a9036502ce05980c883f300ac2568a18807329fc020801d007212b44f8834f140106ce5228a7f09de140c2568a1913e201d40388a3482bb29fc020801d07360e7c165830f13e212b44f5404187360e840af804102e605b40a58a488083057c1ce83a114e605940ae8a5a803b29140508029085a29fc1e9839d0742010453980bd05da0d041a88a1b053607e41128a7d019606cc282801d14b50bb65228a7f0592017403181dd03f102f65228a7f0236044c50d80bd146d01065228a7f00820bb408d8113142202f451642ed94fe010452280a1005210b40358a2f14d9010652280a1005210b453f839b073e0bb42568a1906a20b24165820300c20c0c5418511081228d427e811300810d7e50b851114650bb6522811b067101ae1cd839f05e60d7c10140418106040c0358a01008228d2097c9e5029a27aa06cc35506b2288409780d880ef010c03b41d185da0c942c8836e809b01340e84431807e00f452a442d81da03ac538409d815202721d2ca8f140e2a121b3c39b073a25841e8895e869f0c3c63642f787360e7c17b835f14490cfe17a85fc82730cb41a740cf952a0cfc546407187360e7c038830f1856284a05fc043017e04e205ec0bd06a20b2403080ce836b11942358043008e0d9a05dc3a509a501de05d8b928083010403b413987420e7c018813882ef05dc0da8ba487e301bc5f743df81ae196203bc03307420e7c03b80bd00490f4e1e982f105de2a221e9cc7b151d0ede54583b714b10eae1d58a94847f0e741d0823e875729741db8a86874f000c46d43a583fa0ad21c8ca9514fe0e8c528436581a62fec1bc8364871f046c0898a0885c30b8450e436d856e0d4a1b5ca470746294a1afc379058d0d6e5ed8be0869b2944532819713e90d2e5288a7703e6287219fc44514c905f61cd83a102f90cee05f869e8667315c4d44213842617c2198c28303962cb2186cb31163a065c55c42ff84ce09ac03242bb8386073c32342b9866a16ba14ec41b08ea0f3c3838bc8852f10cc653429585fa3232061c475081e10a424a829d01860a5414b8b6a81870a7423a840f0852125406d8c0d0bea0a7c061429d881e11d41c884ca836306140d8429189420a045eb428f84c210741418c7318d508ee2408c6319da32e211ac253184108ce2c48b94842f127c14e4213973a04fa102c33513a907fe1978c1483d309f424f8335049a03fc1bb829d19b9074e266823a83a30e741cd83de82d7106c671416989d217dc2c98bc304fa07420abc4e50b65051613f8ace827301c401240f183a61ce4131894081af002401a8033041902d60048055006a00cc0298b60811f073c3bc400988e6023c078813909320cb41b4816b0976002420a8c1b186e179c2f285df17aa15dc2c085a90b1205a41a5834d096612bc5ee82b9016a039c1e680d586b62dec16b82130a1a0352004c13901e20da419684990012023c248848d08e6035c1e483d1139e055c2b085cf189223c206bc13901e20da424c81450012023c246847308be12bc2eb85ab100e103406b8797174e07a20b5c08f027203c40b58473082a05141488369093216a41fa87f683d31efc00787ae82d7051424687f8828b0e3400440f180120e1409c814501e207fc470414583d203c6047816b01e210b40a241e9801207a414787ec83d305ac0788009011e30b41238be10bce17ac2d584eb192e23842be884e82d7123464288e301e2023c2398223137210341e8816a81e303c409c800908be07a443e88e1174e07fe007892483d30e1400441958f6e003c3d540f181e204e4004848d08be0e1443f88e3174e003c49340f1801204e4078845f070a21ec46e8ba7001e247a078c08f183617942d483d108e616ec09c800907120e1407888c882d30aec1e983a4827305a40478415027200242498473071a065412784cb0bca16a40f48c530f5107a62498009071a1f8a0cac91b11820f4424e416b839610b45b54169891a124c004838d0fc904e60b581950272023c2498753133221dc1318be116ea05a20cac16b027200240478493082a12dc1cb87531332098c5f085e70fc60e4c4b682fd0baa21120b5c493091a269c09cc08f091a124c239840d07a204e40b580d7075616e20b5c139085a023c0a2c3d108e6340a09cc08f07a200242498463027205143a8870319f207fc1028c0b02d104e604783d1081a0024246849310f2266c1c4884702d225bc0e781390b1d051604783d10012124c2398145183617942ef85a90b12)))) (q (q (ReplayFast.packedGroup 6 0x1c01f80130d32019c33982490106195a033c03f00ce025432b4067807e004c34c805300aa07c412c822f04ea089423c8007097200cc01b8a67166e2b9c3338349068e33ea01fc03f00aa014c03381f1045e050c01a8225162d019e033820700d9019e033806b00db001c23b84950c9a01c41408c1d0ca901ae23b8007092a09b432d82230502307433840678026001c07c826f0cba001c05a80f903be09f46888664807f00e40098693007e194c103826d00d900fe01c80130d26014c02a81f1044a08bc01c8051006600c401a80550c16031454b8adf032e07745704013813e00fc0098091091e0dec35f814300120204307807f00a600c401a80550456019c5524013802600fc004837b00a601541178271102201c459d4013807e0024231837b04ea063c009801117f22814121403f800e020404e803f015a11d40358bc9057217942d485bb0cbd01ae0568475013e01ac60c40ad813a027c1bd8081000e1ac43528335015a19cc1258169085e183a056c00706f600fc24a8667012a0a0432b84d918f2054a035c03f000e125401980370bca16a4258821d06a611bc06b806a807f0dec040803f000d02760198037066e0d4a01fc037006a0f24560809d007d027e1bd8081000e015402b862b013e0f8c04c809d813a2e8c15c80ad079a0f4436486a105b61a2a056c68907061a7204fc035006e2b041e48631018618ca01fc03f0d5a030c358409d8d7e0f443674081800e027c1bc867f0072123c34180810cf60ae404e409f86f2001c1bd867b0d060ae420a809d8cf22e841c18676813300c401b8abd16920c1c5a6409583d602d2048c0090916195a043c0f90c4d02162cc85de80830a0411182a8807f1ab41e886a8800f001c020803f06f21a1201fc00700821b4402a8057010a00e41f18087007e07c402980550cd208ac1108b40807f001c020803e810b021400380410da21b4c23a8087179217942d48091093619a2048c659001200cc01b84b1043a0d4c23783de810b001c02086d10da611d40438bc90bca16a4042408780a6014401a803700aa015c1e483d115820d72042c0070082054c334403f807e196203ac1e10442038a031c39717a101061c6806306f20dec2fd86170c261874131804100e9020e13982068103102c20a840f19e61ae203dc335195d01de20784ca80eb11d420d8b7280e3088c112864c80c70a34019803700c6118c237835280c7063c009801102120912020c0ff0c21001e0038041000e018c0098011021d018e0038063070a0e34308800f006600c432f836915fa2bbc55d81170c0901b6036800f00df19bc01c867280db198c01c866680c70e3430a400780ba119c0c7805d051a10fc029805100aa015c5e3800700c606fa035c66104421942033c6670442195a031c0130255017634d8669007e006a020c6690d36003c33a403f8cd202d400181eb0ce900e624480b6805704140f78c9c803b002c00e8a41013e02144fd401d803a02940058a40803b278c005c60300160fc404e400b814e02a452f400194fe0bdc000400582be0e6c1d0814b02c10006000815f003a0e6c1d0814b047e0582000c01d14fe0f4c522839b073e0004544800506a2080407a89f10a2228d40408771144500160008041150600740358a4514fe2a240548a8f07a60e6c1cf8a03143200ac20484ef09fa140c005834105960c0c187800513e1002e0008a19148a280c00e804100d629fc54480a907a6026451a800b00e227c2005c001148a280c50c8a89015201040158a8f1506102428d811b0269000600e8a7f07a601040358039148a03b410e839b073e000418182cb058e0d041a88061001600fc03a84f3015a146c1aa805d13ba17fc094838f0269017603580ed0682087403a80ad00c202641aa805d0672046c4f683590252277a02ec9e1071e0ce201fca7f07a60074020839f0736000418182cb06820d44005803f058e01740358039148a03b410e8401080a01c463680870642019c031802b013213cc51889f909fe0242031c0ed0736285450489f7062e01b427f85010b0a13cc2b9836f005a1a1c19483570956328201fc06b148a03b401f8a17005602b2005ca45013a31b4301400194fe29140378a7f07a6007401c8041000201ac52280ed043a01ec0418075001613bc0258bcd0ae601dc0318a1514620d446614063812a0d4407a82c906be144402e8063065611140ee8a28812b0c4c50b8a0906560c5c22289f7141a02bc04a400b80d62914076821d00ea012c2b9800a810729fc1cd839f04020c3c50b8a15062e31b44fb407b94fe0f4c00e8039008200040358a4501da0e6c1cf802b09de012c5e685030ae60014005830f05960d04056803f06560f3c1b3400b93de27b41958317088a276c4f380af03060772002c01d148a29fc08d808300162b54063834103e21774164400180d62914076821d14fe00dc1cd839f000a0d0416482cb009e0184187860300ea13bc0258bcd0ae60c9454089ef00ee0d7c519811b0106040c00089ff06b20cec51040778226158a03ac02b005a00a409789dc80d708fc2184005948a03b41cd806b00ea00fc1928571150e1564204800505ae0f3434883790cf900fe1aa8a4501da29fc01b8405080e0e6c1cf8a81007e0d6451080f3025228cc04c8a17040201dc06c807a81330444059407594fe) (q (ReplayFast.packedGroup 6 0x146004820c807f097413086f28077130c0f587168073126421582d3079e0ee42b68318806f0ba41778b46806b10ac2d5854306460fea019c2f908560c6200bcaeb02362ad200ac5190a9a32fa008c47f17ea32b2003c011000e00e40414011812a001e01c8007002a015401f8011002e0f2401986cf0d06019c35f83cb00da1b32019c0170792001c028805503b6004402980330c761a040e5822f067900ce00b83c900ce00cc31883d10c5900ce00b83c900ce001c019864707a2190a019c0170792019c0378267006607140c28b1306f201d43494033802e0f24033800700a201540ed806f007200d435c82bb04ea143a00bc00700a201540ed806f00a6005c31882bb0065005e00b800700a201540ed806f00a6072c019c22f00e100c61d68c94802f001c02e806f00721924323863d090210ac38486228023001c0288031006e0154019801103b600ea008c05d00221a2c0198057007e01542228099002e0f82019c05d00221a2c003863d03960144003805503b62cc2008c03f0066001c0088647064610ac01c8649083601bc00a80550102179c2d58447079201b2040c41b192500ce00380110c8e0c8c21586450072001c14e86488023004401f838d0c310046028805d007e004400380970072005401a8055064602040198a4b149a2b1430e80851636157c58881db03562c52042c411035a06bc2908c870b6900ce042800700a200cc02a81db03962b8a042c06f000e014402a81f3010a076c0e58b24810b014c02a822e8103104403784b7090213141918411086e0be4028805d007e00440038097002a01542f385df0a8616ac22584470792020418d89fd059e321c10c81a702b62b22040c3230822001c00a8055035206ac643815914ad0176040803f807e1b4401c86d3000e192c0378c950bce16ac20183c9006a00dc04286c315820172042c03f000e192c01c86d3192a179c2d58c96810301bc23d8085010200e4003801500aa072c1128649192a17942d484970c8a056431b853f19a502161c9861881030154029822f00de001c02881db00e30894594406f8072001c32b86350caa193413f847500e2079c3124017800e005400b805700dd01d65ae85e70bca14a429c8be70c160acc331406d82b2334a01cc03900da00fc02a805300a2015c1ae860b06fa19fc1f186b9000e190c01881d70c5a01d40e2807f0d6a0f3c555406d8072001c029805100aa015c03682df07c602041be863a8103001c323864101020dec31f408187a2103401980370b42068415e811715d901b6003805100aa076c03681cb038618c203ac007002a005c02b838900df10e4253838505ba0f1a036c03906f60df4037805500ae0f8c0368697057a1a02037c037165d01b61e88b34807f020401c806d092a021c2fa85f10bf214a42a284eb050600fc35c806f00ea19c410381890c62091c6118c4f0c1901be01f808100da18c42bd80850ca900fe040803900da00fc20c809100de18b42bd80850ca5024603684190506125404385f909d617c42a285f50a52020401c827b0ca6081c316824707ae182a043cd0700d90216136820680eb125403686710caa01d4128860c810300fc367806d039600fc3198495007e1b3c0368435083215ec68386bf0cae17d400485ab006a00dc67983b10816326a03ac1e3050d01b60368075000e00fc32486470852188c042826d01010216003806d0c46191c2148075001200cc01a820f010318dc628863880eb00240038033006a091c107863701f218e2036c0070c8e001c31a8007007e192431180070072190c2428cf080cf00d401b83ae80cb0314637403f80ca310c01f4065810a00fe23a8495000e191c21a803f03762f2201fc631007e001c019803500ca002434b86470d02141c35c847d04aa19c410781eb048e035c0e1828300cd019601f8007006a1a5c32386810caa0614283825d16ba070c29586b8807f00fc23f80070c6e0a0c24a8c6b0be2139465c8604807f00fc032865104ba087c0f0823b0c11019614084a108fe001c029805100aa015c0c981e10c6a31c4032403f894211fc003803f012a18e46388606807f11fc01f406383c2018a035c5b117023192033c21d06b5010614081cf021a2eb201fc4a1049e0faa01dcb2f060e2ab2013c429172d004e20f8bba800f001c009803f08ea019c013803b0cba03e4336809500ea193a01dc027007e019c0038475092a00ec020865b17e617942ef85a9169e199421483d101b612c414c8b8c808300ec0138067007e02543268b5d0bce2f5411e83d10cc900ee033803f00a6014402a805700760bfc01d8095007e019c135800701f2181a01dc223004e00fc0038be10bca16a425c849500ce0e5c01d8475096601042e281df00d6035c608865080d7014c02a822c8083014c019803700aa0d141a1822d15d100ee5ae8267044207846804027800e00fc0338475183217ac27585e50b521504130841d092a0694013806b0cca088c14085bb189201045d482ab05e203b40b881cd07b205ec2a7803b009501ae02a8053045a001c01f806708ea30642ef8b4f00a210a40e78bad03ba135c594865b012a01c2033c03f08ea001c31881c70c4d00fe01f806700d6189401c862d00da00fc318406d844a11ec003849517be3072035c067007e001c103826d010e18a2033c633007f) (ReplayFast.packedGroup 6 0x21244a9833501ad00ee01d8085077a10cc08189ae810b00ec05a8bed0be203e45ce816f11d100ee01d812f010a0df409e8495065e02a2097c03b085204bc5f6827d020605a201dc42902ba127c01d41a189d217dc14b412f8866068204dc2bd025e026a0d0c1031319020e1298082816b25ec4ba883904fa02d20c3c37b0005040e07f82fd0205057641a8973030e0572042cbed0bea17c42fc8529173a1514275816f04fa021407c881a807700ec214883704a6061c26b827d192214945c28b5b0109065e19180488327122429641698bea17c42fc85290a8a13ac042884082cb20f422c894c802b03fc00a416396122ad40898af6802b09e400a415d892a2b0a0aac27901fe058a001c38b000502de24f8335016d040e126816916da040a08ec263023904ce1f6895282170a5c5c08c6080070e3400140f184c613a42f48c60815f2d946544003800602bc49489b3137a095c4dd88e5032e2d9c02b40af815e26c44bb8433124e238c14284a102ca2e12057c0af135e24944ba8257023902be20780af123e2e8448240af84ae02bc08e80f911b902be12b88c912e60a1425080ff034101ee5d688c2800702bc001898b1282272c0b78593178615aa001c0f10006244449f840f00f624ca001c0f10006042c4e4847502a9042e207807b0251000e00188d2815f02bc085890f127a32a42f88b9d01be24c2085c24d02d207a422e40af815e042c207842902662e42085c90d125e098c0c940af84fa095c24f810b02ba25ec21980ae82bb05745c341a1881e10a45c38ad90be2114411b419d87920f445d889c2833310cc38741978bbe01da0c9c49f086613b20c4c40f00ee01ec2ef88d3169e33220aac15501fe2b1c0c44183866a060c2f14173884605ca0a2c21f0289062626385df0b1203fc1ba837307ee116c0e9418389d2343a03ac48104d2131c03a85df07e633520c0c411186a30920bdc21b0b7e2e3a0bbc2fd16fa037a0b9c2c3091e060204ec5f30be2307c04e417187a208f201ac411006902d607f80b482df03fc1024167866a10ba0b2cb5b00ad058e19a8014819b00ac06641618d2a28fa0afcaeb1612044457b40c38396030a081c27d054a136a05ac217016902a613e8362805b00b40548113020505762078c7282b71184235836d000103b600082b701d9056617e871482a710a45cd414b8852127c5cd41498dea1c9438d8c010ea5051e60086da827b2554059884a827310a468941358f6a1ee415e87b2825f15e409c412b872e1034114412991da000c49940db8e6e036c395400f8eae1ce4007872e823f0cbc2f0411d973e155c26440b9843e02e2028c05104e904161d586b681eb03d41b24025820a0092059c4110165042612d8c6681ab116c06a4017802e2c22071c5ed01c6042456d4117823e047454c4025820e07b4012410f8dc61b6c00786dc821b044408e8af68213046c54d40e581ca2fa458182a11651040e5568abd088a2ae2054c55d1605029e23a84a2814b103c03d40a3829204f405240a18146029c05040a3814202ac0518aa0806f0b9401b408f8396023a052c3a108e1028605280a101522aa2052ca9d014a2c02072c1c117d20a8c14f8b06819703945b880ca81e72c3c1518b4281db0ff4202831081d703ac076817102c62c8a076c0eb163e059c59340eb82ca05cc0b78b2081b30c8c06c40e38226044454c40db81f21dd2020c223008103662fa8049882216ac2b483090092111a05bc263087a177c05b40d7864608c2064c9b704ca2562063c4291a2d020e03f8413030e0bec2e680ff0b1e164c2b4852917860c2c6628443010503060f084a117d502fe2418487116d02f60cc83a3000d00b65798afb088a2bfa014c02f005a00a4553403b81fe344a003c00701822182003c853000e09dc05e8863017e2094063881710be032406d85f1173a03dc1be882f1982210c65f856f089e21343c3803b0516207442e83bb101d031e06386f881931be40608861017e20940638c69102d031e060886106fa214c0638843017a218c40e84a103e2121c12d81e1043e319c29a82270429031e060837b10c1030e12d81a281831e1c05e8863017e2094003828b103a203c14485f109ca1be45698c24817f02f443180f91039001e42f8007103a02f443180f9104a030411184a105022e1c2f884e510c232545658b3f102e091c30081eb17f20cc44074007817a218c40e84a105022e1c2f985a901f2209406085bb0792312411180bf10ba15042f884b90c5e0dec4218cb1109a12a40038817044e0a440f08a6b02a2170c1e2834304062cf2060c47508f621841ff8816817f0ed41e783db168902f61c68786816710a40c381cf04fa092c26b80b30a9216d418240b985022d441604053815212cc2578053064d02de26584c907ca113427640b581fe08d2059c1870852073c5d98ca2815f093c13e8b850be2151427284c908a21722049c323012502b61cc8b7f17d9001e00380c0813f001c0a34025800e0092049c41b0125027625d81fe8137105c5274099881a02e204ac48101c5024623f8d0c80670c8c019408788f23102034c09b00d1021612983d6810712f464740818012082203ac4b7037901c623d851280df12ec2d2406d88260672033c4951819017623b8c5280af09e428c40558822338201fc263007d014e07680eb0965))) (q (q (ReplayFast.packedGroup 6 0x37c2c680d70a72225c08488c6807f0324457403b817e20644288831000e0314191809a804f02240ba808a804b07541ee80cc8047216c45a895d00762672008c33318dd00261c5838d0006009c0048011007e008c0f58c9d01ee26f419a898b05fa0ddc2c685a90b1e16ac43389d90856035c4b288f5044601745cb8cb100ae274a011c9d9117a26f44c582fd066a1b54145818f097601544b2827504822fe407b88f508c600941bb84a50046163403189d280ab10ac17e8335034a12ec2f783230822163c2c685650ad2150c29c805500660c7417182d100d213fc2ad88f5094a018c08482be807f000c0088009004e00fc0f58c9d01ee01b4070897680db00440018027001200fc0f58c9d01ee0cd40ac81eb01a900fe0048027007e009c0048003002207d424f83351142261c2148cc91a26323407b82fb193a252c0ef809d06f225ba008c0090022009a02bc3c9176226aa008c011131627644478437137a12ec0e5886703aa104c0c28a6302ed0046622801112ee21fc4dc82830396136c2fa85f10b562e742908bdd12ae0de44c94011988a0a54008403f92ee22b412d80a88063031403d4011817220ea004c027000600240088031007e07ac64e8c99048e25e44dd80f705fa309c03b403f83d6327407b8c99048e00fc06f84e90bd23264123807718ee219201fc68d0d1e20f44c4841d066a073c63b85e70bbe17a42f585290b56162428a84eb182e32fc1fb83ef00da067c5cb844b02da01f41778cb30262048c07382ae8063000c05b811d03d6327407b8c99048e20d463b82330bbd004600180090516063c0138031048209d401f80f717f206440ef8057115e25e442888e505fa10745ae821f0022179c04a89950ad226dc0b98959171e26ea02bcbf903be12ec19a807501be13a42f4806f0bd2015c5ae84a5103d01d619a88a3107a234c20e84a500e901be63b88188063009c08e80b7113630ec2ef8b4f11920a0438989748013009c01880870012027c44088510386061420e85b30bce01bc0ea8a62813f0024049c0f101bd02361318c60801320f42d98873107a06140e180090bce14a42d58c3f02ca05044c48403192e0f240808982810f02dc08e886d016a20d2018c027010e02344578979110226ec64a85e50a72179c2d584810126256401883c9013e26545d88c97136d027e08488e4811b023445188bb04c60292046c18310e62624134808c810f009c05b811d113621b424080af18e1015e2f48481180a0f9c29940278006015c4be89b1010e07ac056802b0516327408388590186272c35989c717da17d42d580270792027c1e889c0818721644e5895b011201fc4758281156d02b64e589b1093e25f44428d070bea272c442828308662f9444289c7039616ac27a885903aa06140d8841314c60fe418a8cf4810f26c44be80ad0516063c459825b11d6272c1408087138d02b645989cb12fa10cc44288eb1396030c4e3405780ae02b442d80fb133a317c2f285a908fe26cc2ec88ec81f7216c2d985e50b5223b423a85bb033a2722056c26312fe257442d80ad0bce15a45c789c880af03ec14b85f109ca015c2d9884a80af03ec13182970be2139403b805681f720dc46580fb02ae17c207dc2810e2625ea070c2130582238a06acc9d01ee25dc19a837309d217dc16088d08173097c19a8c4510e22e441418185038617d42f885f90a522e7427582ad06e20fa40cf81131a2502d614780af89422322056cc7700ee215a054c8e305fa087c0f082c1017217cc2f88539173a0dc422781f7022204fa046c1450311021e5f685f30a8217d42a1849f0866068c5eb81c102a206e40db89c5011a02b41698445063d01ee1b4811e80af215c4e389c912f6126423a841d033101264a3807f106d000e1c58002807709944e14003871a00ec001893f0006012401d805700f6021c482809983422f72043c03b0092000c02b81f5121901ee02b891303ea240a02bc91f122a11e41b487011189000e024803b0006015c4888929123a0cb449985e30b1a15dc2d48087056e0da424c859f07ea0f245e5893480af00ec024805700f6241448980af17b901ee19a849508522e442f88b9d0bc610a45c885f1173a17cc2d485810aee0cd4481847906d232c426f859f0ade021c5f580e105ce0ac41e780fb01a9015e01d80030092015c48f8907084a2fb42f985770b5224541b48427032624aa02bc00300760124214890700ae244c47d82f90b2e24840cb85f500f5015e2148bed0bea17cc5ea85a900ae0be448a8cd9032e24aa02bc8f9015232c2024c03b0092243449f89250866127c26a85f1173a037c4974049800600ec02b80b505fa10ac024809912520cd40948827172e301c2db412987920f445d88934813310ac01d849509aa17d42d580990252009c410412987920f445d889208207104c23b83d1026e04aa04cc2fd08563232024c2fd0856040c48089290646037c2c785ab0092026449a410385fa10ac24a84d50bea32342d582fd085623ec19180990092248205ac057085624cc48f8b910bea02d41bf88fc816b16ac10d88228153088c45f405792222414214890717220cd42f88b9d0bde0dfc47b403b871a000c0c3803b06fa02a41d3812901fe148c2c785930a52145c5e1805719de04ca054c97912fe20f44a680ff19fa059a042c99d132a) (ReplayFast.packedGroup 6 0xe241c2801d004e1f4c3d385c70ba2339a00ec7dd01261f42004c02f001200743fc4009805e00b4004800506f200741c1803103421f62018c7e517ba1f62017c02d001200141bc801d006200ba019c1950fbd00c600e8383006217c427285c718861f8a018cca9052e1f5a016c02d003a202a016c005001200743fd8383003a0de43f387db004f02345ba8bdc801300140048379004e00b43fc802d072a0c4c18187e5092a187c30d87ef065e0da423c843d161a2d2c2ba85cf031604e4029402d805a00be01e87f6804f00241bc880b00121fec004880908ea103c61285e50bbe15dc2c480270fe21f9c5868c7f039100b624a8c1105721f72015c0f90e4500a63a4872708660762013c7e706d21fc2003c019004e058a002c007071a0014003802b0eca1dcc3ba82b9070e1d6a002c007071a0014003802b0eee10a41c38030800b001c1c6802b000a00a43b44005800e0e1c0158007081e0e2c00284750e8a2d8c3af402b800e00761c38008800f001c40380070dd6001c3fb800708ea00743e58263070a1c443f6401d800e007440487ed023a0e0c3eb401d85722ebc4b14007800e1bb4373802f0dbe0e145d786e4800f00b43fc802d003a1f3417d8389070a1f64003802b0fdd00763e682fb0822202c00e8429092a0e0c26a87d9000e17d42f8817b161615a45ce8131007100b62078035007a11d463285e70a86169c2d587c907120e143ea802d0fd200cc1e183c9059e08643fa403588ea31942ef8b4f0b12179c2b4840f195200d41c4838500760bec01b803f06e900d63e7803505f60e0c1ba87db064600fe585811302d500e618583bf06e900ae06f80390b1e00ac402401d901610a400e403d80521fea01dc7c7014e1f0a01bc323175e290a002cba1000a1cea01ac7f10ff6202c0c087ce80631d9c3a181e50eb900be37386df0dda0014377402d8f92336c3ea401d8ff21fbc0f287cc80371c9407c873280171d5c00d872e800f1f6419187cc800b2e2416685b0800300040188005019e011c022817d00a900160da8031008e010c1cd839d0d461af436583cd074900060028001006e00ba000c00506f60df4005800702fa0074016803503e2000415b8a45143a0b84065403580ae2ef41a5400b86fa00bc02d808a800f0e6c1ce802f07b6001a002c00b01da00141c0815b006a05f417a8048806b0e6c1ce802f07b6013a005c005001605e417a85fd148a29ec08a8a3880170014005830102b6000415b839b073a0f6c067803505c20e6c1ce83c0806b0e741cd83db01e62982005c005006a0cfa002c005001600bc0fe8274801703b402c400580160012017c39b073a0f6c1b0400b87360e741ed836103fa320407a400580b211b4002817d0b360142002c303007600fc00082b707360e741ed80cf06c2013411f8005001600f435d836b14b5002e1ce839b07b6033c0058001005e012c2b9832b151901660ad838080af00041cd871d0e360af438c405580020adc1cd839d07220412024c001073629ec54a89f5017a2942003c049000d013e0a6800780020adc1cd8006809b11942358469073611840bf81fb0145012600082b707fa0e840bf8abe8017002c52080ab147500fe00082e905d62a2201dca0301d100de1fe846106f602ea01ac1610d2a289c08c8a0a80070e1c001400787220d340034031809e0132016ca45143a044408d8a39060227d2012c49b092a1ec2010c4fb002d00660af802100322b72011c495197a12ca006c38700190086086811915e1005e00b81171546048456e4019822a2b6a008c425041500361c68009001a0df41bd838b16d20084001838b00320dec1be80c70092004401188ab113605ec4494023991a079417e889080230044011401984b600341bd837d16d2000c1c58049002200640628aeb056a0094072402b8872129c01a4029892a11d40354019892a006417e84330a8e17d42f88bd50b562e7401488a71152040c452402986e20cd46198171131d00664b6889912d60894038401180320042011c815106e2104036884a8043008c01d89831146253441e826512e1006621981f50031007e1138ab2802320a44198813106a0bec23d8030801b00241bd837d00060e2c024800d05fa00442198c8d003202644c8817b129d00664158d05107d004601f803b01fa006400889bb01ae2562008c0df0b1a15dc2d4801101ae339444b401985fa2144418886501be10ac0cb858e801b000c004838b06fa0dec02484cf09a2015c02e805509f6009401380d301a20ad4030805f00b20374010801f003200ac04b82c505ba15fc0a7870b01420c34006802907c603ac01b802d17a50176451897908ae25c202bc06910790126024805700c60174037817b112a01b44aa406f916226bc036c49506d214c45ab4063939205ec4ae405790b6018c02b4049906e25ec4b489730092073c1b4802516650156034805512da227c4a485cb0b1a14e408488ce80ab10a40e7806d00aa25144488d13018a03dc57280b101c501560e7814b00fe226c062805480db259c0f2894280d320e44148833029620d2031c43310ae20b442582f901b22fb202ec999131a25445c78b7717d9015e42b8815105a001c420884b0646121c062809a8093227441b897b009225a406281cf00ab2b940588a98807f02144d4403b98ea021407e803b007e)) (q (ReplayFast.packedGroup 5 0x4c07f85cd002a163c2c985290a2e2f0c092877c80270dec004837d0f7a1dfc12f81cf003e01fc2b4852908a6066c15b8029026900263da83850f5205543ee4007800a00041be800903aa004c1bd80070dd61b7c36c86db011e087c1c486e1044e3292004c37d0b7a119c2688b99071201e4004401386f60df400380130fbe1f243c2879d0f56099408487f30a76108424480170a52119c22c879080270dec1be80070032007412f80130f961e640e780210a4e15542c68c4d01ee119c3c787a5031a09fc10f8113054d008629c81090f49004e12f807f0026031409380f708ce172c2c7858d0a5214e422c81090f19004e12f87a1039e004c00fc58f0b95004e03f82fb0ad214a4229801303360adc014879e803b001c3c08cf70ef614e4084877c80331f8c3e2878302f60e243e8401797322de42bf4001800a0dec000810f002e0df400c87c90f6e1fdc059878480330dec1be8017003a00643e587bd0b9a09f4126849509d208e42fb8c5c803303bc00c837d06f6009c3d9401d8fc61f143da80b30f05006613e80ff0039005e377837d06f61f3c3fd87e710121f04041878a80030004002801706f6001c37586d7028e1b6200bc00506f6001c0058001800a00041be87cf06f60df400387990f961e0460087a4800f09b461c8018800300bc002837d06f60004003826d0fee1e743c28c010f55001e61c8019002e001c1058020802f096c12f8814800300bc002837d06f612fc00b824709a209b401680250f421e2404c82250af601fc3eb87950882000400f402d8fc61e0c02087a8802f0dec61c8b690032053c0188017004b10a40128b9a80332da401640178ffe1e84132878880230064008801680631f843cd878302862fdc58c402f800a1fec1bd88090fce0cbc2e5858d0aee00bc13687a30f16019406b87f107061f6a017c5cb0b1e2f545b48cd9100500b60408c68805305041d94027885212546548b6505f62e6c1ba80ff0f6900761498af880030004039400980021302002c009000a1d9c00e838d0dcd00763b4801d0bbe2d3c373838b005100762d986f6800b002400e858b003a00240028389071a0de437186e10122103c375401d8012001400e8379004e1d5200ec00500120074016832f0b5d00b61bc82b90e9e0e0c3a3810b04c21bd200ec00506f200243ab832f08fe0072013c7770ee632a42f88b9d17ba1d2c1c586ec803b16bc37787750716103c38685af0e990026004838d003a1fe400e8009000a0de41c287e90fbe1eac131847f06d214f200ec009000a0de400e838d0fca0e241c287d917ba16342d487ef0fca339c3d7401d80120e34004800506f2) (ReplayFast.packedGroup 3 0x1071a001c002837d06f6000c3b4876508521c9c3a8873f08f20a041118be300ce008c3b083c9079e0da421084890ec604ec3ac400780020e340038003000a002c1be837b01b6006c004802b0e61002e0038003000a0dec007400780060004002837d06f6001c00587450e821cf438c832f090e1c8c21480c08017001c0058227092a0524004872b0df61c7c14082230b822cfc14583a8801312540a9400787fe04b463440038002000c000800d000a09b464c837b04da2d4c634801103aa330c0724001800a0004003800906f600ca004c00906f6043a004c37d06f600243d983d50f8900261bd8009065e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16594 : (runProg 6 (evenMask 217) (s16594,get4 s16594 0) p16594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u108 := (R u112 (R u111 (R u110 Z2481 110) 111) 112)
  have u104 := (R u112 (R u111 (R u110 Z2482 110) 111) 112)
  have u128 := (R u112 (R u111 (R u110 Z2483 110) 111) 112)
  have u80 := (R u112 (R u111 (R u110 Z2484 110) 111) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5045 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1328,(R Z6082 u108 108),Z1328,Z1328⟩,(R u117 Z2742 117),(R Z3986 u78 78)⟩,⟨⟨Z249,Z5284,Z249,Z249⟩,⟨(R u32 Z1560 32),(R Z6630 u104 104),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u57 Z2953 57),(R Z4498 u120 120)⟩,⟨⟨(R Z620 u15 15),Z5531,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1919 u109 109),(R (R Z7428 u80 80) u104 104),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3390,(R Z4768 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z5741,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u110 (R (R Z2399 u78 78) u109 109) 110),Z3719,(R (R Z4909 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5106 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u60 Z1398 60),(R Z6210 u104 104),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u117 Z2784 117),(R Z4119 u15 15)⟩,⟨⟨(R u4 Z345 4),Z5371,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1618 32),(R (R Z6787 u80 80) u104 104),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 Z3012 57),(R Z4606 u120 120)⟩,⟨⟨Z669,Z5553,Z669,Z669⟩,⟨(R Z2026 u104 104),Z7576,(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3498,(R Z4798 u78 78)⟩,⟨⟨Z1101,Z5777,Z1101,Z1101⟩,(R u121 (R u117 Z2551 117) 121),Z3782,(R (R Z4948 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5149 u86 86) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1497,(R (R Z6326 u80 80) u104 104),Z1497,Z1497⟩,(R u117 Z2848 117),(R Z4222 u109 109)⟩,⟨⟨(R u65 Z427 65),(R Z5421 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1744,(R (R Z6916 u64 64) u128 128),Z1744,Z1744⟩,(R u121 (R u117 Z3142 117) 121),Z4689⟩,⟨⟨Z864,Z5586,Z864,Z864⟩,⟨Z2136,(R (R Z7732 u64 64) u128 128),Z2136,Z2136⟩,Z3575,(R (R Z4845 u78 78) u120 120)⟩,⟨⟨Z1182,(R Z5826 u109 109),Z1182,Z1182⟩,Z2660,Z3833,(R Z4978 u15 15)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5181 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1515 32),Z6486,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u121 Z2932 121),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R u4 Z554 4),(R (R Z5477 u91 91) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1815,Z7107,Z1815,Z1815⟩,Z3317,(R (R Z4740 u15 15) u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5698 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2230,Z3647,(R (R Z4877 u78 78) u109 109)⟩,⟨⟨(R u57 Z1239 57),Z5966,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2717 u120 120) u124 124),Z3874,(R Z5015 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5053 u15 15) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1336,Z6106,Z1336,Z1336⟩,(R u117 Z2752 117),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5299 u120 120),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1571,(R (R Z6654 u104 104) u108 108),Z1571,Z1571⟩,(R u121 Z2977 121),Z4530⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5536,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1945 u46 46),(R (R (R Z7452 u64 64) u80 80) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3425,(R Z4773 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5749 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u112 (R u111 Z2435 111) 112),Z3733,(R (R (R Z4917 u15 15) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5127 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6246,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u53 Z2808 53),(R Z4134 u86 86)⟩,⟨⟨(R u4 Z352 4),(R Z5378 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6823 u104 104),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u121 Z3039 121),(R Z4626 u109 109)⟩,⟨⟨(R u111 Z744 111),Z5558,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R Z2055 u48 48),(R (R Z7642 u64 64) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3531,(R (R Z4807 u78 78) u91 91)⟩,⟨⟨Z1132,(R Z5785 u120 120),Z1132,Z1132⟩,Z2585,Z3799,(R (R Z4956 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z5156 u86 86),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u32 Z1501 32),Z6358,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2881 u64 64),Z4246⟩,⟨⟨Z462,(R Z5455 u91 91),Z462,Z462⟩,⟨Z1762,(R Z6965 u104 104),Z1762,Z1762⟩,(R (R Z3181 u46 46) u64 64),(R Z4694 u120 120)⟩,⟨⟨(R Z911 u86 86),(R Z5659 u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2151,(R (R Z7817 u64 64) u128 128),Z2151,Z2151⟩,Z3594,(R (R Z4851 u78 78) u109 109)⟩,⟨⟨(R u32 Z1190 32),(R (R Z5834 u109 109) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2666,Z3840,(R (R Z4994 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5212 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1519,Z6495,Z1519,Z1519⟩,(R u121 Z2939 121),(R Z4366 u91 91)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1831 4),Z7120,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3337,(R (R Z4745 u15 15) u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z5709 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u60 Z2245 60),Z3675,(R (R Z4882 u78 78) u109 109)⟩,⟨⟨Z1256,Z5985,Z1256,Z1256⟩,(R u53 Z2724 53),Z3878,(R (R Z5021 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5074 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1340,Z6126,Z1340,Z1340⟩,(R u53 Z2756 53),(R Z4066 u15 15)⟩,⟨⟨(R Z303 u15 15),Z5352,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1599,(R (R (R Z6685 u64 64) u108 108) u128 128),Z1599,Z1599⟩,(R u121 Z2981 121),Z4565⟩,⟨⟨Z653,Z5541,Z653,Z653⟩,⟨(R Z1973 u104 104),(R Z7495 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3445,(R Z4778 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z5757 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u111 Z2446 111),Z3739,(R (R Z4929 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5137 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1447,Z6266,Z1447,Z1447⟩,(R u53 Z2818 53),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨(R u68 Z372 68),(R (R Z5393 u109 109) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u1 Z1663 1),Z6831,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u60 Z3074 60) u64 64),(R Z4642 u109 109)⟩,⟨⟨(R u32 Z770 32),(R Z5564 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u57 Z2091 57),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3553,(R Z4814 u78 78)⟩,⟨⟨Z1153,(R Z5794 u109 109),Z1153,Z1153⟩,Z2610,Z3806,(R (R Z4965 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5164 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1506,(R (R Z6398 u64 64) u128 128),Z1506,Z1506⟩,(R u57 Z2918 57),(R Z4282 u109 109)⟩,⟨⟨(R Z491 u78 78),(R Z5462 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1776,(R (R Z7008 u64 64) u128 128),Z1776,Z1776⟩,(R u110 Z3204 110),(R Z4718 u120 120)⟩,⟨⟨Z917,(R Z5664 u109 109),Z917,Z917⟩,(R u110 Z2180 110),Z3614,(R (R Z4860 u78 78) u109 109)⟩,⟨⟨(R u32 Z1202 32),(R Z5859 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u60 Z2677 60),Z3859,(R Z5002 u15 15)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5266,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6514 u108 108),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u121 Z2945 121),(R Z4406 u120 120)⟩,⟨⟨(R u68 Z574 68),(R (R Z5504 u91 91) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3352,(R (R Z4751 u78 78) u86 86)⟩,⟨⟨(R u4 Z989 4),Z5716,(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2316 u46 46) u47 47),Z3691,(R (R Z4894 u78 78) u120 120)⟩,⟨⟨Z1288,(R Z6010 u108 108),Z1288,Z1288⟩,(R u53 Z2729 53),Z3882,(R Z5028 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5087 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1366,(R Z6150 u108 108),Z1366,Z1366⟩,(R u53 Z2760 53),(R (R Z4106 u15 15) u120 120)⟩,⟨⟨Z334,Z5363,Z334,Z334⟩,⟨(R u32 Z1611 32),(R (R Z6747 u64 64) u128 128),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u60 (R u57 Z3002 57) 60),Z4582⟩,⟨⟨Z658,Z5546,Z658,Z658⟩,⟨(R Z1998 u47 47),(R (R Z7530 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3470,(R Z4787 u78 78)⟩,⟨⟨Z1093,(R (R Z5764 u109 109) u120 120),Z1093,Z1093⟩,(R u57 (R u53 Z2518 53) 57),Z3775,(R Z4940 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5144 u86 86) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1471,(R (R Z6290 u64 64) u128 128),Z1471,Z1471⟩,(R u117 Z2843 117),Z4198⟩,⟨⟨(R u1 Z404 1),Z5411,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1720,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1720,Z1720⟩,(R u57 (R u53 Z3116 53) 57),(R Z4678 u120 120)⟩,⟨⟨(R u1 Z819 1),Z5579,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u121 Z2119 121),(R Z7692 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3566,(R Z4825 u78 78)⟩,⟨⟨Z1177,(R Z5812 u120 120),Z1177,Z1177⟩,Z2634,Z3828,(R Z4973 u15 15)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5170 u86 86) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1511 32),(R Z6426 u104 104),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u57 Z2927 57),Z4310⟩,⟨⟨Z541,(R Z5471 u91 91),Z541,Z541⟩,⟨Z1790,(R (R Z7036 u64 64) u128 128),Z1790,Z1790⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4735 u15 15) u78 78)⟩,⟨⟨(R Z964 u91 91),Z5679,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2198,Z3620,(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5871 u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,Z2689,Z3863,(R Z5010 u15 15)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5275,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1554 32),(R (R Z6531 u64 64) u128 128),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u60 (R u57 Z2949 57) 60),Z4478⟩,⟨⟨Z605,Z5522,Z605,Z605⟩,⟨(R u53 Z1874 53),(R (R Z7369 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3359,(R (R Z4762 u78 78) u86 86)⟩,⟨⟨(R u68 Z1004 68),Z5724,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 (R u110 Z2385 110) 112),Z3712,(R (R Z4904 u15 15) u86 86)⟩,⟨⟨Z1317,Z6038,Z1317,Z1317⟩,(R u53 Z2736 53),Z3886,(R (R Z5034 u15 15) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5046 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1329,(R (R Z6098 u64 64) u128 128),Z1329,Z1329⟩,(R u117 Z2745 117),(R Z3988 u78 78)⟩,⟨⟨Z250,(R Z5286 u109 109),Z250,Z250⟩,⟨(R u32 Z1562 32),(R Z6634 u108 108),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u57 Z2954 57),Z4506⟩,⟨⟨(R Z621 u15 15),Z5532,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1924,(R (R (R Z7433 u64 64) u80 80) u128 128),Z1924,Z1924⟩,Z3413,(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u68 Z1013 68),Z5742,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u112 (R u111 Z2432 111) 112),Z3725,(R (R Z4911 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5107 u86 86) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z6214 u108 108),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u117 Z2785 117),(R Z4122 u86 86)⟩,⟨⟨(R u4 Z346 4),Z5372,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1620 32),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u57 Z3013 57),(R Z4608 u120 120)⟩,⟨⟨(R Z675 u46 46),Z5554,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2033,Z7586,Z2033,Z2033⟩,Z3503,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z1102,Z5778,Z1102,Z1102⟩,Z2576,Z3784,(R Z4951 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5151 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1498,(R (R Z6330 u80 80) u108 108),Z1498,Z1498⟩,Z2869,Z4230⟩,⟨⟨(R u65 Z428 65),(R Z5422 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,(R (R (R Z6945 u64 64) u80 80) u128 128),Z1755,Z1755⟩,(R u121 (R u117 Z3149 117) 121),Z4690⟩,⟨⟨Z882,Z5653,Z882,Z882⟩,⟨Z2138,(R (R Z7768 u64 64) u128 128),Z2138,Z2138⟩,Z3589,(R Z4847 u78 78)⟩,⟨⟨(R u32 Z1184 32),(R Z5827 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2661,Z3835,(R Z4991 u15 15)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5182 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1516 32),(R (R Z6489 u64 64) u128 128),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u121 Z2934 121),(R Z4346 u91 91)⟩,⟨⟨(R u4 Z555 4),(R Z5479 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1822 4),(R Z7112 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3323,(R (R Z4741 u15 15) u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z5704 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u111 Z2233 111),Z3651,(R (R Z4878 u78 78) u109 109)⟩,⟨⟨(R u57 Z1242 57),(R Z5970 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2718 u120 120) u124 124),Z3875,(R (R Z5017 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5056 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1337,(R Z6110 u80 80),Z1337,Z1337⟩,Z2753,(R Z4026 u78 78)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5302,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1593,(R Z6666 u104 104),Z1593,Z1593⟩,(R u121 Z2978 121),(R Z4538 u120 120)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5537,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1948 u46 46),(R (R (R (R Z7478 u64 64) u80 80) u104 104) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3427,(R Z4774 u78 78)⟩,⟨⟨(R u53 Z1041 53),Z5752,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u112 (R u111 Z2436 111) 112),Z3735,(R (R Z4920 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5129 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6249,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u53 Z2809 53),(R (R Z4158 u86 86) u109 109)⟩,⟨⟨(R u4 Z353 4),(R Z5386 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6827,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u60 Z3066 60),(R (R Z4633 u109 109) u120 120)⟩,⟨⟨(R u111 Z746 111),(R Z5560 u109 109),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R Z2056 u48 48),(R (R Z7651 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3534,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩,⟨⟨Z1135,Z5788,Z1135,Z1135⟩,Z2607,Z3800,(R (R (R Z4958 u15 15) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5157 u86 86) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1502 32),(R Z6377 u104 104),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z2883 u64 64),Z4250⟩,⟨⟨Z466,(R (R Z5456 u91 91) u109 109),Z466,Z466⟩,⟨Z1763,(R (R Z6970 u64 64) u128 128),Z1763,Z1763⟩,(R (R Z3182 u46 46) u64 64),(R Z4696 u120 120)⟩,⟨⟨(R Z913 u86 86),Z5661,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2157 u46 46),(R (R (R (R Z7836 u64 64) u104 104) u108 108) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3595,(R Z4857 u78 78)⟩,⟨⟨(R u32 Z1191 32),(R Z5837 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2667,Z3841,(R (R Z4998 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5216 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1520,Z6497,Z1520,Z1520⟩,(R u121 Z2942 121),(R Z4367 u91 91)⟩,⟨⟨(R u4 Z563 4),(R (R Z5486 u91 91) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1833 4),(R (R Z7136 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3339,(R (R (R Z4747 u15 15) u78 78) u120 120)⟩,⟨⟨(R u4 Z984 4),Z5711,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u60 Z2256 60),Z3677,(R Z4889 u78 78)⟩,⟨⟨(R u121 Z1268 121),Z5986,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u53 Z2725 53),Z3879,(R Z5023 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5077 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1344,Z6130,Z1344,Z1344⟩,(R u53 Z2757 53),(R Z4074 u15 15)⟩,⟨⟨Z327,Z5354,Z327,Z327⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z6686 u64 64) u108 108) u128 128),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u121 Z2982 121),Z4566⟩,⟨⟨Z654,Z5542,Z654,Z654⟩,⟨Z1977,Z7502,Z1977,Z1977⟩,Z3451,(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u117 Z1069 117),Z5759,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u111 Z2447 111),Z3741,(R Z4931 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5138 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1464,(R Z6270 u104 104),Z1464,Z1464⟩,(R u53 Z2820 53),(R Z4182 u86 86)⟩,⟨⟨(R u1 Z392 1),(R Z5395 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R (R Z6838 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u60 Z3075 60) u64 64),(R Z4644 u109 109)⟩,⟨⟨(R u32 Z772 32),(R Z5565 u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u57 Z2093 57),(R (R (R Z7681 u64 64) u108 108) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3557,(R Z4816 u78 78)⟩,⟨⟨Z1160,(R Z5795 u109 109),Z1160,Z1160⟩,Z2611,Z3823,(R Z4967 u15 15)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5166 u86 86) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1508,Z6418,Z1508,Z1508⟩,(R u57 Z2920 57),Z4290⟩,⟨⟨(R Z492 u78 78),(R Z5463 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1782,(R (R Z7015 u64 64) u128 128),Z1782,Z1782⟩,(R Z3206 u128 128),Z4730⟩,⟨⟨Z928,Z5671,Z928,Z928⟩,(R Z2186 u108 108),Z3615,(R (R Z4864 u78 78) u120 120)⟩,⟨⟨Z1205,Z5862,Z1205,Z1205⟩,(R u60 Z2680 60),Z3860,(R Z5003 u15 15)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5267,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6526,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,Z2946,Z4414⟩,⟨⟨(R u68 Z580 68),(R (R Z5505 u91 91) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1848 68),(R (R Z7342 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3353,(R (R Z4752 u78 78) u86 86)⟩,⟨⟨(R u4 Z990 4),(R Z5717 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2318 u46 46) u47 47),Z3696,(R (R Z4899 u78 78) u120 120)⟩,⟨⟨Z1302,Z6022,Z1302,Z1302⟩,(R u53 Z2731 53),Z3883,(R (R Z5030 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1367,Z6162,Z1367,Z1367⟩,(R u53 Z2761 53),(R Z4113 u15 15)⟩,⟨⟨(R u4 Z335 4),Z5364,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1612 32),(R (R Z6778 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u60 (R u57 Z3003 57) 60),Z4586⟩,⟨⟨Z663,(R Z5547 u120 120),Z663,Z663⟩,⟨Z2000,(R Z7533 u104 104),Z2000,Z2000⟩,Z3471,(R Z4789 u78 78)⟩,⟨⟨Z1097,(R Z5766 u109 109),Z1097,Z1097⟩,(R u121 (R u117 Z2538 117) 121),Z3776,(R Z4942 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5146 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1472,(R Z6302 u80 80),Z1472,Z1472⟩,(R u117 Z2844 117),Z4206⟩,⟨⟨(R u65 Z415 65),(R Z5414 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,(R (R (R Z6877 u64 64) u108 108) u128 128),Z1726,Z1726⟩,(R u57 (R u53 Z3122 53) 57),(R Z4679 u120 120)⟩,⟨⟨(R u65 Z840 65),Z5580,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2123 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3568,(R Z4838 u78 78)⟩,⟨⟨Z1179,(R Z5813 u120 120),Z1179,Z1179⟩,Z2635,Z3829,(R Z4974 u15 15)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5171 u86 86) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1512 32),Z6442,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u57 Z2928 57),(R Z4314 u91 91)⟩,⟨⟨(R Z543 u91 91),(R Z5472 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1808,(R (R Z7067 u64 64) u128 128),Z1808,Z1808⟩,(R (R Z3235 u47 47) u64 64),(R (R (R Z4736 u15 15) u78 78) u91 91)⟩,⟨⟨Z966,(R Z5685 u109 109),Z966,Z966⟩,(R Z2210 u47 47),Z3635,(R (R Z4872 u78 78) u120 120)⟩,⟨⟨(R (R Z1233 u96 96) u120 120),Z5954,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R (R Z2713 u120 120) u124 124),Z3866,(R Z5011 u15 15)⟩⟩,⟨⟨⟨Z225,(R Z5277 u109 109),Z225,Z225⟩,⟨(R u32 Z1555 32),(R (R Z6566 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u60 (R u57 Z2950 57) 60),(R Z4482 u109 109)⟩,⟨⟨Z606,Z5523,Z606,Z606⟩,⟨(R u53 Z1879 53),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3373,(R (R (R Z4764 u78 78) u86 86) u120 120)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u112 (R u110 Z2386 110) 112),Z3713,(R (R Z4905 u15 15) u86 86)⟩,⟨⟨Z1325,(R Z6042 u80 80),Z1325,Z1325⟩,(R u117 Z2737 117),(R (R Z3974 u15 15) u78 78),(R (R Z5035 u15 15) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5049 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1333,(R (R Z6100 u64 64) u128 128),Z1333,Z1333⟩,(R u117 Z2747 117),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5290 u109 109),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1566,Z6646,Z1566,Z1566⟩,(R u57 Z2955 57),Z4510⟩,⟨⟨Z637,Z5533,Z637,Z637⟩,⟨Z1928,(R Z7434 u80 80),Z1928,Z1928⟩,Z3417,(R Z4770 u78 78)⟩,⟨⟨(R u53 Z1027 53),(R Z5743 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u112 (R u111 Z2433 111) 112),Z3727,(R (R (R Z4913 u15 15) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5109 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6226,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u117 Z2787 117),(R Z4126 u86 86)⟩,⟨⟨(R u4 Z347 4),Z5373,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1623 32),Z6795,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z3015 57),Z4614⟩,⟨⟨(R Z676 u46 46),(R Z5555 u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z2052 u48 48),(R Z7637 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3527,(R (R Z4803 u78 78) u91 91)⟩,⟨⟨Z1129,(R Z5779 u120 120),Z1129,Z1129⟩,Z2581,Z3787,(R (R Z4954 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5153 u86 86) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1499,(R (R (R Z6346 u64 64) u80 80) u128 128),Z1499,Z1499⟩,Z2878,Z4234⟩,⟨⟨Z459,(R (R Z5427 u91 91) u120 120),Z459,Z459⟩,⟨Z1760,(R Z6953 u104 104),Z1760,Z1760⟩,(R (R Z3179 u46 46) u64 64),Z4691⟩,⟨⟨Z885,Z5654,Z885,Z885⟩,⟨Z2140,(R (R Z7796 u64 64) u128 128),Z2140,Z2140⟩,Z3591,(R Z4848 u78 78)⟩,⟨⟨Z1186,(R Z5830 u109 109),Z1186,Z1186⟩,Z2663,Z3837,(R Z4992 u15 15)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5189 u86 86) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1517,(R (R Z6490 u64 64) u128 128),Z1517,Z1517⟩,(R u121 Z2936 121),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u4 Z557 4),(R Z5480 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1825 4),(R (R Z7117 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3331,(R (R Z4742 u15 15) u78 78)⟩,⟨⟨(R u4 Z978 4),Z5707,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2235,Z3671,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩,⟨⟨(R u57 Z1248 57),Z5974,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2721 53),Z3876,(R Z5019 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5065 u86 86) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1338,Z6122,Z1338,Z1338⟩,(R u53 Z2754 53),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨Z281,(R Z5309 u120 120),Z281,Z281⟩,⟨Z1594,(R (R (R Z6670 u64 64) u104 104) u128 128),Z1594,Z1594⟩,(R u121 Z2979 121),Z4549⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5538 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1949 u46 46),(R (R (R (R Z7482 u64 64) u80 80) u108 108) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3430,(R Z4775 u78 78)⟩,⟨⟨(R u53 Z1043 53),(R Z5753 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u112 (R u111 Z2437 111) 112),Z3737,(R (R Z4922 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5130 u86 86) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6250,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u53 Z2810 53),(R Z4166 u86 86)⟩,⟨⟨(R u68 Z361 68),Z5388,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z6828 u64 64) u128 128),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u60 Z3072 60),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨(R u111 Z747 111),(R Z5561 u109 109),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u57 Z2086 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3540,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z1137,(R Z5790 u109 109),Z1137,Z1137⟩,Z2608,Z3801,(R (R Z4960 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5159 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1503 32),(R Z6379 u104 104),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u57 Z2914 57),(R Z4254 u91 91)⟩,⟨⟨(R Z487 u78 78),(R Z5458 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1764,(R (R Z6981 u64 64) u128 128),Z1764,Z1764⟩,(R Z3183 u46 46),Z4702⟩,⟨⟨Z914,Z5662,Z914,Z914⟩,⟨(R Z2159 u46 46),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3596,(R Z4858 u78 78)⟩,⟨⟨(R u32 Z1196 32),Z5856,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u60 Z2668 60),Z3854,(R Z5000 u15 15)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5259,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1533,Z6506,Z1533,Z1533⟩,(R u121 Z2943 121),Z4382⟩,⟨⟨(R u4 Z564 4),(R (R Z5487 u91 91) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1836 4),Z7150,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3341,(R (R Z4749 u15 15) u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z5713 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u60 Z2258 60),Z3683,(R (R Z4890 u78 78) u120 120)⟩,⟨⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2726 53),Z3880,(R (R Z5025 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5080 u86 86) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1363,Z6142,Z1363,Z1363⟩,(R u53 Z2758 53),(R Z4082 u15 15)⟩,⟨⟨Z329,(R Z5355 u109 109),Z329,Z329⟩,⟨(R u32 Z1607 32),(R (R Z6710 u64 64) u128 128),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u60 (R u57 Z3000 57) 60),Z4567⟩,⟨⟨Z655,(R Z5543 u109 109),Z655,Z655⟩,⟨Z1981,(R Z7506 u104 104),Z1981,Z1981⟩,Z3456,(R Z4782 u78 78)⟩,⟨⟨Z1077,Z5760,Z1077,Z1077⟩,(R u111 (R Z2453 u109 109) 111),Z3756,(R (R Z4933 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5139 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1469,(R Z6274 u108 108),Z1469,Z1469⟩,(R u53 Z2821 53),Z4190⟩,⟨⟨(R u1 Z395 1),(R Z5396 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1700 65),(R (R Z6847 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u60 Z3078 60) u64 64),Z4674⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5576,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u57 Z2095 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3563,(R Z4820 u78 78)⟩,⟨⟨Z1161,Z5805,Z1161,Z1161⟩,Z2613,Z3826,(R Z4969 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5167 u86 86) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1509,Z6422,Z1509,Z1509⟩,(R u57 Z2921 57),(R Z4298 u120 120)⟩,⟨⟨(R Z514 u15 15),(R Z5467 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1787,(R (R Z7021 u64 64) u128 128),Z1787,Z1787⟩,(R (R Z3232 u47 47) u64 64),Z4732⟩,⟨⟨Z935,(R Z5672 u109 109),Z935,Z935⟩,Z2189,Z3616,(R Z4866 u78 78)⟩,⟨⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5864 u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,(R u60 Z2681 60),Z3861,(R (R Z5004 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5271,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z6529 u64 64) u128 128),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,(R u60 (R u57 Z2947 57) 60),Z4418⟩,⟨⟨(R u68 Z586 68),(R Z5508 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1854 68),Z7343,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3355,(R (R Z4758 u78 78) u86 86)⟩,⟨⟨(R u68 Z999 68),(R Z5721 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2319 u46 46) u47 47),Z3707,(R (R Z4900 u78 78) u120 120)⟩,⟨⟨Z1310,(R (R Z6026 u64 64) u128 128),Z1310,Z1310⟩,(R u53 Z2732 53),Z3884,(R (R Z5031 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5096 u86 86) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1394,(R (R Z6166 u64 64) u128 128),Z1394,Z1394⟩,(R u53 Z2762 53),(R Z4114 u15 15)⟩,⟨⟨(R u4 Z339 4),(R Z5365 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1614 32),(R Z6781 u80 80),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z3010 57),Z4598⟩,⟨⟨Z664,Z5550,Z664,Z664⟩,⟨(R Z2001 u47 47),(R (R (R Z7556 u64 64) u104 104) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3472,(R Z4793 u78 78)⟩,⟨⟨Z1098,(R Z5767 u109 109),Z1098,Z1098⟩,(R u121 (R u117 Z2544 117) 121),Z3778,(R (R Z4944 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5147 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1473,(R Z6305 u80 80),Z1473,Z1473⟩,(R u117 Z2845 117),Z4210⟩,⟨⟨(R u65 Z418 65),Z5417,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,(R (R Z6883 u64 64) u128 128),Z1729,Z1729⟩,(R u57 (R u53 Z3123 53) 57),(R Z4680 u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z5582 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2125 121),Z7697,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3570,(R Z4839 u78 78)⟩,⟨⟨Z1180,Z5816,Z1180,Z1180⟩,Z2649,Z3830,(R (R Z4975 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5178 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1513 32),(R (R Z6446 u64 64) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u57 Z2929 57),(R Z4330 u91 91)⟩,⟨⟨Z546,(R (R Z5473 u91 91) u109 109),Z546,Z546⟩,⟨Z1813,(R (R (R Z7081 u64 64) u80 80) u128 128),Z1813,Z1813⟩,(R Z3237 u47 47),(R (R Z4737 u15 15) u78 78)⟩,⟨⟨(R Z967 u91 91),(R Z5686 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2212 u47 47),Z3642,(R Z4874 u78 78)⟩,⟨⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5958,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,(R (R Z2714 u120 120) u124 124),Z3868,(R Z5012 u15 15)⟩⟩,⟨⟨⟨Z242,(R Z5281 u120 120),Z242,Z242⟩,⟨(R u32 Z1557 32),Z6594,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u57 Z2951 57),Z4489⟩,⟨⟨Z607,(R Z5524 u109 109),Z607,Z607⟩,⟨(R u53 Z1885 53),(R (R (R Z7391 u64 64) u108 108) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3375,(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R u68 Z1008 68),(R Z5730 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u112 (R u110 Z2388 110) 112),Z3715,(R (R (R Z4906 u15 15) u86 86) u91 91)⟩,⟨⟨Z1326,(R Z6077 u104 104),Z1326,Z1326⟩,(R u117 Z2738 117),(R Z3982 u78 78),(R Z5042 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5052 u15 15) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1335,Z6102,Z1335,Z1335⟩,(R u117 Z2748 117),(R Z3994 u78 78)⟩,⟨⟨(R Z277 u86 86),Z5298,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1568,(R (R Z6650 u64 64) u128 128),Z1568,Z1568⟩,(R u57 Z2956 57),Z4529⟩,⟨⟨Z639,(R Z5534 u109 109),Z639,Z639⟩,⟨Z1937,(R (R (R Z7443 u64 64) u80 80) u128 128),Z1937,Z1937⟩,Z3422,(R Z4772 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z5748 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 (R u111 Z2434 111) 112),Z3729,(R (R Z4915 u15 15) u86 86)⟩⟩,⟨⟨⟨Z35,(R Z5114 u86 86),Z35,Z35⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6234 u80 80),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u53 Z2807 53),(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u4 Z351 4),Z5376,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1627 32),Z6798,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u121 Z3036 121),Z4619⟩,⟨⟨(R Z677 u46 46),Z5557,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z2053,Z7641,Z2053,Z2053⟩,Z3530,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z1130,(R Z5784 u120 120),Z1130,Z1130⟩,Z2582,Z3789,(R (R Z4955 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5155 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1500,Z6350,Z1500,Z1500⟩,(R Z2880 u64 64),(R Z4238 u120 120)⟩,⟨⟨Z461,(R Z5453 u91 91),Z461,Z461⟩,⟨Z1761,(R (R Z6958 u64 64) u128 128),Z1761,Z1761⟩,(R Z3180 u64 64),Z4692⟩,⟨⟨Z899,(R Z5655 u109 109),Z899,Z899⟩,⟨Z2145,Z7801,Z2145,Z2145⟩,Z3593,(R Z4849 u78 78)⟩,⟨⟨(R u32 Z1187 32),(R (R Z5833 u109 109) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2665,Z3839,(R Z4993 u15 15)⟩⟩,⟨⟨⟨Z175,(R Z5192 u86 86),Z175,Z175⟩,⟨Z1518,Z6493,Z1518,Z1518⟩,(R u121 Z2938 121),(R Z4362 u91 91)⟩,⟨⟨(R u4 Z560 4),(R (R Z5482 u91 91) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1828 4),Z7118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3333,(R (R (R Z4743 u15 15) u78 78) u109 109)⟩,⟨⟨(R u4 Z980 4),Z5708,(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2239 u108 108),Z3674,(R (R Z4881 u78 78) u109 109)⟩,⟨⟨(R u57 Z1250 57),Z5982,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u53 Z2722 53),Z3877,(R Z5020 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5067 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1339,Z6125,Z1339,Z1339⟩,(R u53 Z2755 53),(R Z4042 u78 78)⟩,⟨⟨(R Z302 u15 15),Z5312,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1595,(R Z6682 u108 108),Z1595,Z1595⟩,(R u121 Z2980 121),Z4551⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5540,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u110 Z1968 110),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3441,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u117 Z1064 117),Z5755,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u111 Z2445 111),Z3738,(R Z4925 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5132 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6254,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u53 Z2817 53),(R Z4168 u86 86)⟩,⟨⟨(R u68 Z366 68),Z5389,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6829,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R (R u60 Z3073 60) u64 64),(R (R Z4635 u109 109) u120 120)⟩,⟨⟨(R u111 Z749 111),(R (R Z5562 u109 109) u120 120),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u57 Z2089 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3548,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨Z1143,(R (R Z5792 u109 109) u120 120),Z1143,Z1143⟩,Z2609,Z3803,(R (R Z4964 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5161 u86 86) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1504 32),Z6394,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u57 Z2917 57),Z4274⟩,⟨⟨(R Z488 u78 78),(R (R Z5460 u91 91) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1765,(R (R Z6991 u64 64) u128 128),Z1765,Z1765⟩,(R u110 Z3203 110),(R Z4714 u120 120)⟩,⟨⟨(R Z915 u86 86),Z5663,(R Z915 u86 86),(R Z915 u86 86)⟩,(R Z2161 u46 46),Z3613,(R Z4859 u78 78)⟩,⟨⟨(R u32 Z1197 32),(R Z5858 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u60 Z2671 60),Z3858,(R Z5001 u15 15)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5264 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z6510 u104 104),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,(R u121 Z2944 121),Z4398⟩,⟨⟨(R u4 Z566 4),(R Z5498 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z7166 u64 64) u108 108) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3351,(R (R Z4750 u15 15) u78 78)⟩,⟨⟨(R u4 Z987 4),Z5715,(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2264 u48 48),Z3684,(R Z4893 u78 78)⟩,⟨⟨(R u121 Z1280 121),(R Z6006 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2728 53),Z3881,(R Z5027 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5082 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1364,(R Z6146 u104 104),Z1364,Z1364⟩,(R u53 Z2759 53),(R (R Z4090 u15 15) u109 109)⟩,⟨⟨Z330,Z5362,Z330,Z330⟩,⟨(R u32 Z1608 32),Z6737,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u60 (R u57 Z3001 57) 60),(R Z4574 u120 120)⟩,⟨⟨Z657,Z5545,Z657,Z657⟩,⟨Z1984,(R (R Z7521 u64 64) u128 128),Z1984,Z1984⟩,Z3458,(R Z4783 u78 78)⟩,⟨⟨Z1088,(R Z5762 u109 109),Z1088,Z1088⟩,(R u57 (R u53 Z2512 53) 57),Z3763,(R Z4935 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5140 u86 86) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1470,Z6286,Z1470,Z1470⟩,(R u53 Z2822 53),(R Z4194 u91 91)⟩,⟨⟨(R u1 Z398 1),Z5407,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R (R Z6855 u64 64) u128 128),Z1712,Z1712⟩,(R u57 (R u53 Z3110 53) 57),Z4676⟩,⟨⟨(R u1 Z817 1),(R Z5577 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2112 121),Z7689,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3564,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨Z1176,Z5806,Z1176,Z1176⟩,Z2623,Z3827,(R (R Z4971 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1510,(R Z6425 u104 104),Z1510,Z1510⟩,(R u57 Z2922 57),Z4306⟩,⟨⟨(R Z515 u15 15),(R (R Z5469 u91 91) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1788,(R (R (R Z7030 u64 64) u108 108) u128 128),Z1788,Z1788⟩,(R Z3233 u64 64),(R (R (R Z4733 u15 15) u78 78) u86 86)⟩,⟨⟨Z940,Z5678,Z940,Z940⟩,Z2197,Z3619,(R Z4867 u78 78)⟩,⟨⟨(R (R Z1231 u86 86) u120 120),(R Z5865 u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,(R u60 Z2684 60),Z3862,(R (R Z5008 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5273 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1553,(R (R Z6530 u64 64) u128 128),Z1553,Z1553⟩,(R u60 (R u57 Z2948 57) 60),Z4470⟩,⟨⟨Z599,Z5521,Z599,Z599⟩,⟨(R u68 Z1860 68),(R (R Z7361 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3357,(R (R (R Z4760 u78 78) u86 86) u109 109)⟩,⟨⟨(R u68 Z1002 68),Z5723,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2320 u46 46),Z3710,(R Z4903 u78 78)⟩,⟨⟨Z1311,Z6030,Z1311,Z1311⟩,(R u53 Z2735 53),Z3885,(R (R (R Z5032 u15 15) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5101 u86 86) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1395 32),Z6190,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2763 53),(R Z4115 u15 15)⟩,⟨⟨(R u4 Z341 4),(R Z5369 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1617 32),(R Z6782 u80 80),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z3011 57),Z4599⟩,⟨⟨Z666,(R Z5551 u109 109),Z666,Z666⟩,⟨(R Z2002 u47 47),Z7567,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3495,(R (R Z4795 u78 78) u120 120)⟩,⟨⟨Z1100,(R Z5775 u120 120),Z1100,Z1100⟩,(R u121 (R u117 Z2550 117) 121),Z3780,(R Z4946 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5148 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1495,(R Z6310 u80 80),Z1495,Z1495⟩,(R u117 Z2847 117),Z4214⟩,⟨⟨(R u65 Z424 65),(R Z5419 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1736,(R (R Z6900 u64 64) u128 128),Z1736,Z1736⟩,(R u121 (R u117 Z3136 117) 121),Z4686⟩,⟨⟨(R u65 Z851 65),(R Z5583 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2131 u109 109),(R (R Z7704 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3574,(R (R Z4841 u78 78) u109 109)⟩,⟨⟨Z1181,(R Z5823 u109 109),Z1181,Z1181⟩,Z2659,Z3831,(R Z4977 u15 15)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5179 u86 86) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1514 32),(R Z6470 u104 104),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u121 Z2930 121),(R Z4334 u91 91)⟩,⟨⟨(R u4 Z551 4),(R Z5475 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1814,Z7084,Z1814,Z1814⟩,(R Z3259 u128 128),(R (R Z4739 u15 15) u78 78)⟩,⟨⟨Z970,Z5693,Z970,Z970⟩,Z2213,Z3645,(R Z4875 u78 78)⟩,⟨⟨Z1235,Z5962,Z1235,Z1235⟩,(R Z2716 u124 124),Z3873,(R (R Z5013 u15 15) u109 109)⟩⟩,⟨⟨⟨Z248,Z5283,Z248,Z248⟩,⟨(R u32 Z1558 32),(R (R Z6626 u64 64) u128 128),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u57 Z2952 57),Z4490⟩,⟨⟨Z609,Z5527,Z609,Z609⟩,⟨(R u53 Z1887 53),(R (R Z7397 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z3385,(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R u68 Z1010 68),(R Z5731 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u110 Z2391 110),Z3716,(R (R Z4907 u15 15) u86 86)⟩,⟨⟨Z1327,(R Z6078 u104 104),Z1327,Z1327⟩,(R u117 Z2741 117),(R Z3984 u78 78),(R (R Z5043 u15 15) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16594 ok16594)
