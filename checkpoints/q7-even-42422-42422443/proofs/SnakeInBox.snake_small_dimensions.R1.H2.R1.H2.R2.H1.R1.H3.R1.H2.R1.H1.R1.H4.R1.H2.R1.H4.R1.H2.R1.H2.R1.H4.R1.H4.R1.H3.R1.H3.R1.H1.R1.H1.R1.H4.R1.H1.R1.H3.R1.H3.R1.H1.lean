import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s21719 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144008871808172062) (lf 155653) (lf 155653)) (node (lf 93091568025198314593222676) (lf 138546787516494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135255501365446) (lf 7010591492808599076886) (lf 135255501365446) (lf 135255501365446)) (lf 3383707)) (node (node (lf 3288473615) (lf 139646433361950) (lf 3288473615) (lf 3288473615)) (node (lf 8389107741) (lf 8559955859918876213260) (lf 8389107741) (lf 8389107741)) (node (lf 2007157) (lf 140750240350270) (lf 2007157) (lf 2007157)) (lf 1144009971790233646)) (node (node (lf 52231030431759) (lf 837765193437495342) (lf 52231030431759) (lf 52231030431759)) (node (lf 5436416069) (lf 140746884349964) (lf 5436416069) (lf 5436416069)) (node (lf 141304291885280) (lf 855785090578890808) (lf 141304291885280) (lf 141304291885280)) (lf 1144039658604183652)) (node (node (lf 33538393350157) (lf 1008908577555447866) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415303) (lf 6936651393026784149524) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211591) (lf 1044949469739335760) (lf 3211591) (lf 3211591)) (lf 102259816349724))) (node (node (node (lf 1351813) (lf 1144013269854748702) (lf 1351813) (lf 1351813)) (node (lf 4228325415) (lf 1144031961552978006) (lf 4228325415) (lf 4228325415)) (node (lf 128108541542568) (lf 1153025968278323222) (lf 128108541542568) (lf 128108541542568)) (lf 9060335644)) (node (node (lf 5570207763) (lf 8412526040109193527340) (lf 5570207763) (lf 5570207763)) (node (lf 8523341883) (lf 855771899526365196) (lf 8523341883) (lf 8523341883)) (node (lf 8121147479) (lf 118757993988184) (lf 8121147479) (lf 8121147479)) (lf 102263507845178)) (node (node (lf 55528894341157) (lf 8265105211006091182126) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 792721504877281294) (lf 44535388872717) (lf 44535388872717)) (node (lf 3260685) (lf 140749837156408) (lf 3260685) (lf 3260685)) (lf 102258473943068)) (node (node (lf 26941189349415) (lf 963872582355566650) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332555702301) (lf 7969786154746709934100) (lf 53332555702301) (lf 53332555702301)) (lf 3211609) (lf 139646433067036))) (node (node (node (lf 1187973) (lf 8053686302) (lf 1187973) (lf 1187973)) (node (lf 3825639465) (lf 138546787582064) (lf 3825639465) (lf 3825639465)) (node (lf 7315693613) (lf 140748629737510) (lf 7315693613) (lf 7315693613)) (lf 117653515780101)) (node (node (lf 83573018345606) (lf 1135001672419475500) (lf 83573018345606) (lf 83573018345606)) (node (lf 140200551866543) (lf 7969786150348663422988) (lf 140200551866543) (lf 140200551866543)) (node (lf 113643491687329514818043960) (lf 8560081975002093977638) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 123154228576334)) (node (node (lf 783718705347707014) (lf 98961281613876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 53331750412365) (lf 7674638246268285353998) (lf 53331750412365) (lf 53331750412365)) (node (lf 3490079) (lf 140750105591868) (lf 3490079) (lf 3490079)) (lf 963864884028997660)) (node (node (lf 1450033) (lf 1135009369001164858) (lf 1450033) (lf 1450033)) (node (lf 53332690018385) (lf 7969849205141493235732) (lf 53332690018385) (lf 53332690018385)) (lf 3457383) (lf 1026943867054456860))) (node (node (node (lf 81000833945388945089052676) (lf 1135024762163740702) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104466222637234) (lf 6936615359831718608908) (lf 104466222637234) (lf 104466222637234)) (node (lf 13577312605488510992432) (lf 101165807943736) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963864887183458348)) (node (node (lf 12416393365) (lf 1008900882584829996) (lf 12416393365) (lf 12416393365)) (node (lf 11953832472922519257092) (lf 846753702068322316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980541628) (lf 7674701315354766327856) (lf 16980541628) (lf 16980541628)) (lf 117656670634070)) (node (node (lf 12416524455) (lf 1008905280094470196) (lf 12416524455) (lf 12416524455)) (node (lf 16443449493) (lf 1153025967741452302) (lf 16443449493) (lf 16443449493)) (node (lf 3359035) (lf 107758448508996) (lf 3359035) (lf 3359035)) (lf 95665028186140)) (node (node (lf 3959857203) (lf 123152819290188) (lf 3959857203) (lf 3959857203)) (node (lf 57731139018789) (lf 891800697216483350) (lf 57731139018789) (lf 57731139018789)) (lf 3375481) (lf 138546787516444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008901980485435422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915996995733) (lf 1008923972329013334) (lf 103915996995733) (lf 103915996995733)) (node (lf 62129454243941) (lf 828744800982728726) (lf 62129454243941) (lf 62129454243941)) (lf 3506559)) (node (node (lf 5436219409) (lf 6641611587432091074604) (lf 5436219409) (lf 5436219409)) (node (lf 103916399665325) (lf 6493929530858903093260) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389566565) (lf 1044942876427747396) (lf 8389566565) (lf 8389566565)) (lf 963869285229969460)) (node (node (lf 10805772432) (lf 837765195719196718) (lf 10805772432) (lf 10805772432)) (node (lf 7047159881) (lf 6789068429939049660430) (lf 7047159881) (lf 7047159881)) (node (lf 3293443) (lf 1153029269094957112) (lf 3293443) (lf 3293443)) (lf 8926462064)) (node (node (lf 90673421238059478307651596) (lf 102262635069498) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135254427492502) (lf 828750302298963988) (lf 135254427492502) (lf 135254427492502)) (node (lf 3457357) (lf 140751984640088) (lf 3457357) (lf 3457357)) (lf 1035930175722176540))) (node (node (node (lf 319495) (lf 1008908577555300382) (lf 319495) (lf 319495)) (node (lf 4228177943) (lf 1144037459111051360) (lf 4228177943) (lf 4228177943)) (node (lf 909421) (lf 936831192039817238) (lf 909421) (lf 909421)) (lf 126452897726492)) (node (node (lf 1237139) (lf 9371756731943835041836) (lf 1237139) (lf 1237139)) (node (lf 4228243487) (lf 87970326233100) (lf 4228243487) (lf 4228243487)) (node (lf 1040503) (lf 17181179996) (lf 1040503) (lf 1040503)) (lf 9060335692)) (node (node (lf 125906229436579) (lf 9298122879135705120814) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 936836692953399310) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3260687) (lf 7969885255928744820796) (lf 3260687) (lf 3260687)) (lf 123151745007644)) (node (node (lf 34637770743823) (lf 1008908578629353530) (lf 34637770743823) (lf 34637770743823)) (node (lf 69825498701911) (lf 7010591491709087449108) (lf 69825498701911) (lf 69825498701911)) (lf 3318163) (lf 126450682937372))) (node (node (node (lf 1253521) (lf 123151745400862) (lf 1253521) (lf 1253521)) (node (lf 12416614552) (lf 936826794463068174) (lf 12416614552) (lf 12416614552)) (node (lf 7584211047) (lf 882802294725836848) (lf 7584211047) (lf 7584211047)) (lf 125351036698631)) (node (node (lf 1253401) (lf 1026915279751987244) (lf 1253401) (lf 1253401)) (node (lf 4228358201) (lf 1153018271025725452) (lf 4228358201) (lf 4228358201)) (node (lf 1040507) (lf 1153022670817132582) (lf 1040507) (lf 1040507)) (lf 9060614222)) (node (node (lf 1035923583015338118) (lf 98964100186164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418185) (lf 7305739393590442262542) (lf 62127843418185) (lf 62127843418185)) (node (lf 3440941) (lf 936853182406590526) (lf 3440941) (lf 3440941)) (lf 94565516541980)) (node (node (lf 3288702993) (lf 117653516173388) (lf 3288702993) (lf 3288702993)) (node (lf 1585320401457348688) (lf 7674728321559367811092) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3285391) (lf 1135030259721961500))) (node (node (node (lf 11543879812) (lf 123153356161054) (lf 11543879812) (lf 11543879812)) (node (lf 4094124061) (lf 639588119208902668) (lf 4094124061) (lf 4094124061)) (node (lf 974965) (lf 891816091050360892) (lf 974965) (lf 974965)) (lf 1026915282100977708)) (node (node (lf 14564139161) (lf 1026915280557473836) (lf 14564139161) (lf 14564139161)) (node (lf 56630687948871) (lf 855760901323079692) (lf 56630687948871) (lf 56630687948871)) (node (lf 14093884496544902398014) (lf 1153030368069730352) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1026943869269082208)) (node (node (lf 15637749925) (lf 1026919678603984948) (lf 15637749925) (lf 15637749925)) (node (lf 134154915709076) (lf 891790797719519246) (lf 134154915709076) (lf 134154915709076)) (node (lf 3506491) (lf 936857580453101638) (lf 3506491) (lf 3506491)) (lf 837768490630152220)) (node (node (lf 12148170899) (lf 8053981260) (lf 12148170899) (lf 12148170899)) (node (lf 128108474179749) (lf 87970997321750) (lf 128108474179749) (lf 128108474179749)) (lf 3473785) (lf 1144052852273938460)))) (node (node (node (node (lf 1335443) (lf 837768490630152222) (lf 1335443) (lf 1335443)) (node (lf 103915996881045) (lf 9298185951520720978006) (lf 103915996881045) (lf 103915996881045)) (node (lf 62129454243881) (lf 7674692293861860409366) (lf 62129454243881) (lf 62129454243881)) (lf 95666437472284)) (node (node (lf 14026940559) (lf 7895990184446622285868) (lf 14026940559) (lf 14026940559)) (node (lf 103916332548268) (lf 7674521151578461880332) (lf 103916332548268) (lf 103916332548268)) (node (lf 2072821) (lf 1044943975939375174) (lf 2072821) (lf 2072821)) (lf 98965107179572)) (node (node (lf 123156108083344) (lf 95662746730542) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 666610816484802574) (lf 15638012103) (lf 15638012103)) (node (lf 3383707) (lf 936849883737489464) (lf 3383707) (lf 3383707)) (lf 138547391594616)) (node (node (lf 103915728511117) (lf 1008908577555464250) (lf 103915728511117) (lf 103915728511117)) (node (lf 12691792317210438467608) (lf 936836693356052500) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3457359) (lf 1144016568389681180))) (node (node (node (lf 1368199) (lf 102262634922014) (lf 1368199) (lf 1368199)) (node (lf 11437512784544570589206) (lf 1035953266137808996) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 909355) (lf 82469681070102) (lf 909355) (lf 909355)) (lf 9060679708)) (node (node (lf 83417800140907063963435012) (lf 8412553061706957799468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228341791) (lf 6789140486433576091660) (lf 4228341791) (lf 4228341791)) (node (lf 17114783975) (lf 7674638258362913259556) (lf 17114783975) (lf 17114783975)) (lf 8926396492)) (node (node (lf 8412490009117514285188) (lf 1135002771931398190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523106831) (lf 140748226936846) (lf 44535523106831) (lf 44535523106831)) (node (lf 3211543) (lf 936852082894962748) (lf 3211543) (lf 3211543)) (lf 8053309468)) (node (node (lf 91277957943850287122137102) (lf 1026922977138868282) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 69825498701855) (lf 828743701605318676) (lf 69825498701855) (lf 69825498701855)) (lf 3490145) (lf 139646433083420))) (node (node (node (lf 1646745) (lf 8053702686) (lf 1646745) (lf 1646745)) (node (lf 1531963) (lf 846777891659677752) (lf 1531963) (lf 1531963)) (node (lf 8523735143) (lf 96767761432624) (lf 8523735143) (lf 8523735143)) (lf 138546786844677)) (node (node (lf 3825410069) (lf 8412679162496524402732) (lf 3825410069) (lf 3825410069)) (node (lf 1441185969646010416) (lf 7969822179145682452492) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 14020088513050675347516) (lf 1153025969352065062) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 138547525812302)) (node (node (lf 3825541159) (lf 1008905279020580916) (lf 3825541159) (lf 3825541159)) (node (lf 101553310987325458780586000) (lf 8560117990604973473806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3457327) (lf 140750239809598) (lf 3457327) (lf 3457327)) (lf 810743593928343580)) (node (node (lf 797232803100295312) (lf 8053702732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 141302345375905) (lf 972858889681436692) (lf 141302345375905) (lf 141302345375905)) (lf 3457393) (lf 125352379449372))) (node (node (node (lf 81605370651179753903570950) (lf 125351842578462) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 68723570860085) (lf 6493920523659648335884) (lf 68723570860085) (lf 68723570860085)) (node (lf 974899) (lf 1044938478381236284) (lf 974899) (lf 974899)) (lf 810743599364210734)) (node (node (lf 51129237020685) (lf 94566053969964) (lf 51129237020685) (lf 51129237020685)) (node (lf 117661167575174) (lf 8560172032700990390284) (lf 117661167575174) (lf 117661167575174)) (node (lf 17181958390) (lf 140749300269104) (lf 17181958390) (lf 17181958390)) (lf 1144037459580928096)) (node (node (lf 3154485291) (lf 9298194940028278063156) (lf 3154485291) (lf 3154485291)) (node (lf 48934106587159) (lf 8560226076996030562318) (lf 48934106587159) (lf 48934106587159)) (node (lf 3408193) (lf 108857960136774) (lf 3408193) (lf 3408193)) (lf 1008905279020367900)) (node (node (lf 33538930286629) (lf 1008923970718318670) (lf 33538930286629) (lf 33538930286629)) (node (lf 1099005867796758692) (lf 7674593214670058078230) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375485) (lf 94563100622878)))) (node (node (node (node (lf 303109) (lf 1008905279020367902) (lf 303109) (lf 303109)) (node (lf 9002839869819446395028) (lf 117655798153302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62129454227497) (lf 1153024868766679062) (lf 62129454227497) (lf 62129454227497)) (lf 102263641554972)) (node (node (lf 11879587985) (lf 9297942734051098345516) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 1153003977374351372) (lf 1564735) (lf 1564735)) (node (lf 2007221) (lf 114359947477072) (lf 2007221) (lf 2007221)) (lf 102263641718842)) (node (node (lf 11208532131) (lf 963865983540903982) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 7305586271203111387150) (lf 14564335817) (lf 14564335817)) (node (lf 3260681) (lf 972878680890736696) (lf 3260681) (lf 3260681)) (lf 1144052852877934716)) (node (node (lf 96768634421388) (lf 1135009369000886330) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101272265) (lf 140748226986004) (lf 15101272265) (lf 15101272265)) (lf 3244369) (lf 125351037075484))) (node (node (node (lf 1187975) (lf 117653516156958) (lf 1187975) (lf 1187975)) (node (lf 3825639465) (lf 1135032458745413732) (lf 3825639465) (lf 3825639465)) (node (lf 8389533805) (lf 846766900637040676) (lf 8389533805) (lf 8389533805)) (lf 139647037456412)) (node (node (lf 810731505810817156) (lf 963864884029259820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228243487) (lf 7674593209172499939340) (lf 4228243487) (lf 4228243487)) (node (lf 66527500640313) (lf 1153035864822644772) (lf 66527500640313) (lf 66527500640313)) (lf 139646903238732)) (node (node (lf 6912598055) (lf 8486340042399976734772) (lf 6912598055) (lf 6912598055)) (node (lf 12322920481182758518798) (lf 7305658328797149446158) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 3440925) (lf 972880879913992252) (lf 3440925) (lf 3440925)) (lf 810742494416699420)) (node (node (lf 104465417232550) (lf 1035930176930496570) (lf 104465417232550) (lf 104465417232550)) (node (lf 69825364353055) (lf 846758099980615700) (lf 69825364353055) (lf 69825364353055)) (lf 3457381) (lf 117655261069340))) (node (node (node (lf 2885787659) (lf 1026938369496236062) (lf 2885787659) (lf 2885787659)) (node (lf 105016045559987) (lf 5534662810227242549260) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523735087) (lf 855785095008075832) (lf 8523735087) (lf 8523735087)) (lf 837764097616855084)) (node (node (lf 10805780631) (lf 9298122878036193493036) (lf 10805780631) (lf 10805780631)) (node (lf 175925887434800) (lf 1153022669072302092) (lf 175925887434800) (lf 175925887434800)) (node (lf 141304224719037) (lf 7674674293757002055728) (lf 141304224719037) (lf 141304224719037)) (lf 1026938371710943318)) (node (node (lf 7046832169) (lf 1144013269854961716) (lf 7046832169) (lf 7046832169)) (node (lf 123159329702032) (lf 846754801445732366) (lf 123159329702032) (lf 123159329702032)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031)) (lf 963865983540641820)) (node (node (lf 97318457376912) (lf 117655261069388) (lf 97318457376912) (lf 97318457376912)) (node (lf 140752589553824) (lf 792721505414152214) (lf 140752589553824) (lf 140752589553824)) (lf 3359091) (lf 126451891093532))) (node (node (node (lf 9664848006) (lf 126451354222622) (lf 9664848006) (lf 9664848006)) (node (lf 4094074909) (lf 7231790286609372577804) (lf 4094074909) (lf 4094074909)) (node (lf 2023669) (lf 972881983854805054) (lf 2023669) (lf 2023669)) (lf 95666438012974)) (node (node (lf 1279072875734867980) (lf 6862999539014284247086) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4899528773) (lf 8560226075896518934540) (lf 4899528773) (lf 4899528773)) (node (lf 17114775742) (lf 8560136028093227171896) (lf 17114775742) (lf 17114775742)) (lf 125351842578439)) (node (node (lf 33538393350187) (lf 1135006070466347060) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232641470487) (lf 140747018584078) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 972891875030270032) (lf 3547567) (lf 3547567)) (lf 98964099989532)) (node (node (lf 64324987297813) (lf 1135024762163740750) (lf 64324987297813) (lf 64324987297813)) (node (lf 108203214782563847118798918) (lf 7674638250666331865110) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473789) (lf 1026915279751708702))))) (node (node (node (node (node (lf 155655) (lf 837765192095219742) (lf 155655) (lf 155655)) (node (lf 103916265447603) (lf 139646433361998) (lf 103916265447603) (lf 103916265447603)) (node (lf 135255501365414) (lf 7305739397988488773654) (lf 135255501365414) (lf 135255501365414)) (lf 3408255)) (node (node (lf 5435957263) (lf 138546787581982) (lf 5435957263) (lf 5435957263)) (node (lf 68723570810925) (lf 1153002877862707212) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389599349) (lf 891820489096872004) (lf 8389599349) (lf 8389599349)) (lf 98964972601396)) (node (node (lf 1288081174635470870) (lf 7896044228741662457902) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 7047028805) (lf 1153049057351761932) (lf 7047028805) (lf 7047028805)) (node (lf 141304291885280) (lf 1153025970560024632) (lf 141304291885280) (lf 141304291885280)) (lf 1144039658738401380)) (node (node (lf 59926403915789) (lf 1026922976333365306) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 7010438369321756573716) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227975) (lf 140751447769168) (lf 3227975) (lf 3227975)) (lf 963872580610506780))) (node (node (node (lf 1613957) (lf 102259682131998) (lf 1613957) (lf 1613957)) (node (lf 4228325399) (lf 8486529217773582450784) (lf 4228325399) (lf 4228325399)) (node (lf 1049465172316979368) (lf 7674737329858134196246) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 117656670355484)) (node (node (lf 10134659219) (lf 810742498443296812) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 891800696545394700) (lf 516143) (lf 516143)) (node (lf 991351) (lf 140751985180760) (lf 991351) (lf 991351)) (lf 1135009369605242938)) (node (node (lf 88255274378863047984037892) (lf 8486466139891008454702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140365) (lf 828750301896310798) (lf 51132727140365) (lf 51132727140365)) (node (lf 3162383) (lf 1153049060304551992) (lf 3162383) (lf 3162383)) (lf 5100519452)) (node (node (lf 26941189349391) (lf 963872582892437562) (lf 26941189349391) (lf 26941189349391)) (node (lf 68725987057693) (lf 792714904586289172) (lf 68725987057693) (lf 68725987057693)) (lf 3227993) (lf 117653516173340))) (node (node (node (lf 1253509) (lf 138546787221534) (lf 1253509) (lf 1253509)) (node (lf 8120639541) (lf 139646433427568) (lf 8120639541) (lf 8120639541)) (node (lf 8389501005) (lf 828759099197292592) (lf 8389501005) (lf 8389501005)) (lf 117656804573214)) (node (node (lf 963853893275631750) (lf 1144008871808434220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819316910) (lf 792710506405560332) (lf 12819316910) (lf 12819316910)) (node (lf 13872496543862660726840) (lf 7010591501604692099110) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 123154362794062)) (node (node (lf 8486285992611741450374) (lf 963869282075770932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434573) (lf 1153018271159943182) (lf 62127843434573) (lf 62127843434573)) (node (lf 3522847) (lf 1153049060572987452) (lf 3522847) (lf 3522847)) (lf 1008900880973791260)) (node (node (lf 3288719405) (lf 1144016568390123578) (lf 3288719405) (lf 3288719405)) (node (lf 53332555800657) (lf 855765299235373076) (lf 53332555800657) (lf 53332555800657)) (lf 3359083) (lf 1035951066443415580))) (node (node (node (lf 81000834017446539126980612) (lf 1144031961552699422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548349) (lf 7010402336126691033100) (lf 1548349) (lf 1548349)) (node (lf 13577312605488510795824) (lf 1044936279357980728) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1026915279751708677)) (node (node (lf 14563877013) (lf 9298167914032467279916) (lf 14563877013) (lf 14563877013)) (node (lf 15369576645) (lf 1153024868095590412) (lf 15369576645) (lf 15369576645)) (node (lf 2089087) (lf 855780692398161968) (lf 2089087) (lf 2089087)) (lf 117656804851798)) (node (node (lf 15637749927) (lf 1008905280631341108) (lf 15637749927) (lf 15637749927)) (node (lf 16376332484) (lf 7305793436785970806798) (lf 16376332484) (lf 16376332484)) (node (lf 3391803) (lf 140750642446404) (lf 3391803) (lf 3391803)) (lf 95665565057052)) (node (node (lf 483379) (lf 123153356161100) (lf 483379) (lf 483379)) (node (lf 107598678076773038304280644) (lf 936836693490270230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408249) (lf 139646433361948)))) (node (node (node (node (lf 1204357) (lf 95665028186142) (lf 1204357) (lf 1204357)) (node (lf 99517816152213) (lf 9298167937122211463254) (lf 99517816152213) (lf 99517816152213)) (node (lf 66527500755045) (lf 828744801116946454) (lf 66527500755045) (lf 66527500755045)) (lf 3539327)) (node (node (lf 9731956877) (lf 6862972516317008347180) (lf 9731956877) (lf 9731956877)) (node (lf 139100906021045) (lf 6789077436038792790028) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389566517) (lf 936857584882286662) (lf 8389566517) (lf 8389566517)) (lf 1026919680013271092)) (node (node (lf 123156108083344) (lf 837765196256067630) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 6936642382528994508814) (lf 13490512069) (lf 13490512069)) (node (lf 3416479) (lf 7674737348549831868472) (lf 3416479) (lf 3416479)) (lf 9060679792)) (node (node (lf 90673421238059478307602444) (lf 1135009369000869946) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 135254360244374) (lf 846764700808478740) (lf 135254360244374) (lf 135254360244374)) (node (lf 3490125) (lf 17180639324) (lf 3490125) (lf 3490125)) (lf 102262098051100))) (node (node (node (lf 581639) (lf 1026922976333217822) (lf 581639) (lf 581639)) (node (lf 11437512784544570687526) (lf 1135030259722158176) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 893027) (lf 936831192174034966) (lf 893027) (lf 893027)) (lf 8926396444)) (node (node (lf 12013723795) (lf 837764093791649836) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 1044923083876270092) (lf 8523341871) (lf 8523341871)) (node (lf 7986798679) (lf 127554087092318) (lf 7986798679) (lf 7986798679)) (lf 117656670355532)) (node (node (lf 125906229469349) (lf 1008901981559586862) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124504285802504204) (lf 87970460434446) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 3195157) (lf 891816086486958140) (lf 3195157) (lf 3195157)) (lf 125351036698652)) (node (node (lf 34637770711055) (lf 1008908579166224442) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332690001951) (lf 7674674278363839266836) (lf 53332690001951) (lf 53332690001951)) (lf 3375457) (lf 7516831772))) (node (node (node (lf 1384593) (lf 125351037091870) (lf 1384593) (lf 1384593)) (node (lf 101716906541208) (lf 936839988602601510) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523751535) (lf 936845490254381104) (lf 8523751535) (lf 8523751535)) (lf 126452897726494)) (node (node (lf 1677910037) (lf 94565516820524) (lf 1677910037) (lf 1677910037)) (node (lf 4228358193) (lf 6936804511016068513804) (lf 4228358193) (lf 4228358193)) (node (lf 1007675) (lf 7010609516003201613862) (lf 1007675) (lf 1007675)) (lf 8926462030)) (node (node (lf 1384489) (lf 1135006070465986612) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 7674674275065304383502) (lf 62128917192781) (lf 62128917192781)) (node (lf 3457325) (lf 972881979291402302) (lf 3457325) (lf 3457325)) (lf 94566053412892)) (node (node (lf 7583703085) (lf 123151745400908) (lf 7583703085) (lf 7583703085)) (node (lf 141302345441489) (lf 936830092662407188) (lf 141302345441489) (lf 141302345441489)) (lf 3375473) (lf 1144037459110920220))) (node (node (node (lf 1171471) (lf 1135030259721961502) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 5534689831825006821388) (lf 8389107771) (lf 8389107771)) (node (lf 958547) (lf 936852087324147772) (lf 958547) (lf 958547)) (lf 94566926385196)) (node (node (lf 1532051) (lf 1026915281094344748) (lf 1532051) (lf 1532051)) (node (lf 98530627489893313900199942) (lf 1153025967607234572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14093884496544365527102) (lf 1153035865627951152) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1026943869403299936)) (node (node (lf 12416589993) (lf 9371972909123995729972) (lf 12416589993) (lf 12416589993)) (node (lf 16376168596) (lf 1153030365788028942) (lf 16376168596) (lf 16376168596)) (node (lf 3522875) (lf 8560226107782356140102) (lf 3522875) (lf 3522875)) (lf 98961147199516)) (node (node (lf 12550824099) (lf 138546787516492) (lf 12550824099) (lf 12550824099)) (node (lf 134155989721284) (lf 1044923084547358742) (lf 134155989721284) (lf 134155989721284)) (lf 3506553) (lf 783720896249823262)))) (node (node (node (node (lf 89070240841860) (lf 98961147199518) (lf 89070240841860) (lf 89070240841860)) (node (lf 6936804533563976614036) (lf 1035945569556414550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66527500755017) (lf 7969840199041750106134) (lf 66527500755017) (lf 66527500755017)) (lf 95666571690012)) (node (node (lf 10805715085) (lf 8264925065921484406828) (lf 10805715085) (lf 10805715085)) (node (lf 138551150198964) (lf 7969669056758351577100) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980549813) (lf 140750777221190) (lf 16980549813) (lf 16980549813)) (lf 1135006071070359604)) (node (node (lf 123156108083344) (lf 1008901980485681198) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399365) (lf 720658413281001486) (lf 14027399365) (lf 14027399365)) (node (lf 3178761) (lf 936849883871707192) (lf 3178761) (lf 3178761)) (lf 139646433427461)) (node (node (lf 103915460010125) (lf 1035930175722340410) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900407449987383320) (lf 87970863087636) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3490127) (lf 5235114012))) (node (node (node (lf 1630343) (lf 1135009369000722462) (lf 1630343) (lf 1630343)) (node (lf 11437512784544167936022) (lf 1035953266674679908) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 811051) (lf 140747555454998) (lf 811051) (lf 811051)) (lf 138547391594524)) (node (node (lf 10182728842672787832836) (lf 8486340038001930223660) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8523341883) (lf 7231862344203410636812) (lf 8523341883) (lf 8523341883)) (node (lf 17114783959) (lf 6936804524210208047140) (lf 17114783959) (lf 17114783959)) (lf 8926462028)) (node (node (lf 8412526037914533249156) (lf 837768491838160948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232238784527) (lf 7674584203072756809742) (lf 52232238784527) (lf 52232238784527)) (node (lf 3227927) (lf 8560226102284798001212) (lf 3227927) (lf 3227927)) (lf 138546786844700)) (node (node (lf 105015240155303) (lf 1026922977675739194) (lf 105015240155303) (lf 105015240155303)) (node (lf 69825364418639) (lf 1153022669609173012) (lf 69825364418639) (lf 69825364418639)) (lf 3514795) (lf 1008923970718318620))) (node (node (node (lf 1646761) (lf 138546787237918) (lf 1646761) (lf 1646761)) (node (lf 94905178124558541550665770) (lf 855785090914435128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449927759) (lf 1044931881311469616) (lf 7449927759) (lf 7449927759)) (lf 138547391594526)) (node (node (lf 5972893717) (lf 8486466138791496826924) (lf 5972893717) (lf 5972893717)) (node (lf 175926021685304) (lf 828739303424589836) (lf 175926021685304) (lf 175926021685304)) (node (lf 14020088513050675216444) (lf 891803991993270310) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 139646903238734)) (node (node (lf 7046766631) (lf 98963563331636) (lf 7046766631) (lf 7046766631)) (node (lf 15034097864) (lf 1153022669206519822) (lf 15034097864) (lf 15034097864)) (node (lf 3391797) (lf 1153049060707205182) (lf 3391797) (lf 3391797)) (lf 837765192095219740)) (node (node (lf 97318457409704) (lf 138546787237964) (lf 97318457409704) (lf 97318457409704)) (node (lf 140752589619408) (lf 81370169442324) (lf 140752589619408) (lf 140752589619408)) (lf 3482023) (lf 1135032458745249820))) (node (node (node (lf 81605370723237347941498886) (lf 125352379449374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 68723570860077) (lf 6789068428839538032652) (lf 68723570860077) (lf 68723570860077)) (node (lf 811059) (lf 140750106132540) (lf 811059) (lf 811059)) (lf 95666437718062)) (node (node (lf 51131384569877) (lf 1135001672419770412) (lf 51131384569877) (lf 51131384569877)) (node (lf 126457260597382) (lf 1153029266142167052) (lf 126457260597382) (lf 126457260597382)) (node (lf 140754603131070) (lf 140749300285488) (lf 140754603131070) (lf 140754603131070)) (lf 1144037459715145824)) (node (node (lf 3959791659) (lf 98964100481076) (lf 3959791659) (lf 3959791659)) (node (lf 52232775721031) (lf 1153035863346249742) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440961) (lf 140750776664134) (lf 3440961) (lf 3440961)) (lf 1026919677798285340)) (node (node (lf 33538930286613) (lf 1035945568885194830) (lf 33538930286613) (lf 33538930286613)) (node (lf 134155788124324) (lf 1153012774138593302) (lf 134155788124324) (lf 134155788124324)) (lf 3391869) (lf 94563234840606)))) (node (node (node (node (lf 565253) (lf 98963563118622) (lf 565253) (lf 565253)) (node (lf 9002857884217955877012) (lf 1135024762163953750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66528037642313) (lf 7674701301061115166742) (lf 66528037642313) (lf 66528037642313)) (lf 8926101532)) (node (node (lf 14027071633) (lf 6862999537914772619308) (lf 14027071633) (lf 14027071633)) (node (lf 516155) (lf 792721504743063564) (lf 516155) (lf 516155)) (node (lf 2023543) (lf 1044949473497514064) (lf 2023543) (lf 2023543)) (lf 1026922978548154426)) (node (node (lf 12013854883) (lf 1008901980485697582) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 675618015605342222) (lf 15638077641) (lf 15638077641)) (node (lf 3326217) (lf 101161378742328) (lf 3326217) (lf 3326217)) (lf 94560953024540)) (node (node (lf 103365905588364) (lf 1144016568389845050) (lf 103365905588364) (lf 103365905588364)) (node (lf 15101272217) (lf 6493992585651732906004) (lf 15101272217) (lf 15101272217)) (lf 3342673) (lf 7516815388))) (node (node (node (lf 1253511) (lf 123151745384478) (lf 1253511) (lf 1253511)) (node (lf 8120639541) (lf 126451891175526) (lf 8120639541) (lf 8120639541)) (node (lf 7584194637) (lf 792724804620124198) (lf 7584194637) (lf 7584194637)) (lf 98959536406533)) (node (node (lf 1237015) (lf 1026915279751970860) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 6789194529629104635916) (lf 8523341871) (lf 8523341871)) (node (lf 13872496543863466164312) (lf 6789194543922755797030) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 139647037456460)) (node (node (lf 88859811084653856798556166) (lf 837768494254080052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879407095822) (lf 7674593210272011567118) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 3490077) (lf 1153040264479834172) (lf 3490077) (lf 3490077)) (lf 837764092583575580)) (node (node (lf 96768768655502) (lf 9298194943326812946490) (lf 96768768655502) (lf 96768768655502)) (node (lf 1843297) (lf 846758100114833428) (lf 1843297) (lf 1843297)) (lf 3359079) (lf 117655797940252))) (node (node (node (lf 1155085) (lf 1035945568885194782) (lf 1155085) (lf 1155085)) (node (lf 12819341499) (lf 720654015100207116) (lf 12819341499) (lf 12819341499)) (node (lf 7449731119) (lf 936849888300892216) (lf 7449731119) (lf 7449731119)) (lf 837764097751072812)) (node (node (lf 12416393367) (lf 8412724198492798189612) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 7674692288364302270476) (lf 4765294659) (lf 4765294659)) (node (lf 17181942004) (lf 828759094633889840) (lf 17181942004) (lf 17181942004)) (lf 1035945571099918422)) (node (node (lf 7046897705) (lf 8486466143189543338036) (lf 7046897705) (lf 7046897705)) (node (lf 123159329702032) (lf 1153024868229808142) (lf 123159329702032) (lf 123159329702032)) (node (lf 3408183) (lf 936856480941473860) (lf 3408183) (lf 3408183)) (lf 1008901980485435420)) (node (node (lf 97318323159184) (lf 117655797940300) (lf 97318323159184) (lf 97318323159184)) (node (lf 827491) (lf 828750302433181718) (lf 827491) (lf 827491)) (lf 3391859) (lf 1135033558256893980))) (node (node (node (lf 11678113926) (lf 126451891093534) (lf 11678113926) (lf 11678113926)) (node (lf 8389107765) (lf 7674512144379207122956) (lf 8389107765) (lf 8389107765)) (node (lf 2007219) (lf 104464342810686) (lf 2007219) (lf 2007219)) (lf 95665565057029)) (node (node (lf 34636696838159) (lf 810743597954924590) (lf 34636696838159) (lf 34636696838159)) (node (lf 5436416071) (lf 1153035863212032012) (lf 5436416071) (lf 5436416071)) (node (lf 141304359002337) (lf 1153024871048380472) (lf 141304359002337) (lf 141304359002337)) (lf 125353252028516)) (node (node (lf 26941055131661) (lf 1144013269855305780) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 1153049057485979662) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195205) (lf 1153040265822011472) (lf 3195205) (lf 3195205)) (lf 1135006070465789980)) (node (node (lf 93091568025198314593337380) (lf 123152819290190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 108203214782563847118798886) (lf 792716003963699222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506557) (lf 94565516541982))))) (node (node (node (node (node (lf 155659) (lf 95662612267038) (lf 155659) (lf 155659)) (node (lf 101716973740181) (lf 139646433427534) (lf 101716973740181) (lf 101716973740181)) (node (lf 135255433986214) (lf 7674674279463350894614) (lf 135255433986214) (lf 135255433986214)) (lf 3441023)) (node (node (lf 3288473613) (lf 139646433427486) (lf 3288473613) (lf 3288473613)) (node (lf 68723570810909) (lf 720658413146783756) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121131109) (lf 936856485370658884) (lf 8121131109) (lf 8121131109)) (lf 98964972617780)) (node (node (lf 1288081174635470862) (lf 8264979110216524578862) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5973352521) (lf 720657313769357326) (lf 5973352521) (lf 5973352521)) (node (lf 17249059040) (lf 7674728341350577111096) (lf 17249059040) (lf 17249059040)) (lf 126452763590758)) (node (node (lf 90671650296583557193433100) (lf 1035930175722324026) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 135254427492550) (lf 738678309751390228) (lf 135254427492550) (lf 135254427492550)) (node (lf 3260743) (lf 1153049061915164752) (lf 3260743) (lf 3260743)) (lf 1008908577555300380))) (node (node (node (lf 122887) (lf 102259816349726) (lf 122887) (lf 122887)) (node (lf 3825524759) (lf 123153356292192) (lf 3825524759) (lf 3825524759)) (node (lf 128108541313192) (lf 891795195766030358) (lf 128108541313192) (lf 128108541313192)) (lf 123154228576284)) (node (node (lf 1220755) (lf 810742498980167724) (lf 1220755) (lf 1220755)) (node (lf 516127) (lf 936836692819181580) (lf 516127) (lf 516127)) (node (lf 8523800679) (lf 10738188380) (lf 8523800679) (lf 8523800679)) (lf 1144016568860000314)) (node (node (lf 99517413499043) (lf 963865985285799982) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132458639373) (lf 846764700405825550) (lf 51132458639373) (lf 51132458639373)) (node (lf 3211535) (lf 1153029269363392572) (lf 3211535) (lf 3211535)) (lf 5234737180)) (node (node (lf 26941189316623) (lf 9298122885732774887482) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718491165) (lf 1153018271562596372) (lf 68725718491165) (lf 68725718491165)) (lf 3277145) (lf 123151745400860))) (node (node (node (lf 1384581) (lf 139646433067038) (lf 1384581) (lf 1384581)) (node (lf 101716906541208) (lf 1144052852273938544) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389500973) (lf 846773497706807344) (lf 8389500973) (lf 8389500973)) (lf 123154362794014)) (node (node (lf 117657945956486) (lf 963864884029276204) (lf 117657945956486) (lf 117657945956486)) (node (lf 17047216314) (lf 792710506539778060) (lf 17047216314) (lf 17047216314)) (node (lf 13872496542763149099064) (lf 7674674288259443916838) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 125353251864654)) (node (node (lf 1035920284480454790) (lf 1008905279020564532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 6936804512115580141582) (lf 62128917192783) (lf 62128917192783)) (node (lf 3309861) (lf 891817185998585918) (lf 3309861) (lf 3309861)) (lf 1026915279751708700)) (node (node (lf 62125695688749) (lf 1135009369001230394) (lf 62125695688749) (lf 62125695688749)) (node (lf 12986944728738600517712) (lf 855765299369590804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391851) (lf 123152819290140))) (node (node (node (lf 94567664820356) (lf 1035951066443415582) (lf 94567664820356) (lf 94567664820356)) (node (lf 4094124085) (lf 7305550241306580729868) (lf 4094124085) (lf 4094124085)) (node (lf 13577312605488242360368) (lf 140749837697080) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1026915281966759980)) (node (node (lf 12416458905) (lf 9371954890327439704108) (lf 12416458905) (lf 12416458905)) (node (lf 125357748953220) (lf 7674701295563557027852) (lf 125357748953220) (lf 125357748953220)) (node (lf 14093884496544902529118) (lf 855780692532379696) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1144031962022789206)) (node (node (lf 11879653541) (lf 9298167918430513791028) (lf 11879653541) (lf 11879653541)) (node (lf 14497120404) (lf 7674728318260832927758) (lf 14497120404) (lf 14497120404)) (node (lf 3440955) (lf 1153049061109858372) (lf 3440955) (lf 3440955)) (lf 1135002771930857500)) (node (node (lf 12550840499) (lf 125351842578508) (lf 12550840499) (lf 12550840499)) (node (lf 107598678076773038304280612) (lf 972865490509299734) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424633) (lf 138546787581980)))) (node (node (node (node (lf 1335429) (lf 95665565057054) (lf 1335429) (lf 1335429)) (node (lf 103916265447589) (lf 8486529212276024311894) (lf 103916265447589) (lf 103916265447589)) (node (lf 66528037642343) (lf 1153022669743390742) (lf 66528037642343) (lf 66528037642343)) (lf 8925724700)) (node (node (lf 10805715087) (lf 783720898263105580) (lf 10805715087) (lf 10805715087)) (node (lf 139100906021037) (lf 6936651388628737638412) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564533) (lf 108862389321798) (lf 7852564533) (lf 7852564533)) (lf 98964972896308)) (node (node (lf 15033704600) (lf 9297996778346138517550) (lf 15033704600) (lf 15033704600)) (node (lf 14027399367) (lf 7010429358823966933006) (lf 14027399367) (lf 14027399367)) (node (lf 3514795) (lf 7969885253729721565240) (lf 3514795) (lf 3514795)) (lf 138547391594608)) (node (node (lf 103915728511141) (lf 1144016568389828666) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 855771900063236116) (lf 1777753) (lf 1777753)) (node (lf 3359055) (lf 140753058463836) (lf 3359055) (lf 3359055)) (lf 102262634922012))) (node (node (node (lf 1171591) (lf 1035930175722176542) (lf 1171591) (lf 1171591)) (node (lf 11437512784544570687510) (lf 1144037459111116896) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007725) (lf 1153035863883120662) (lf 1007725) (lf 1007725)) (lf 9060614172)) (node (node (lf 1466515) (lf 837764093925867564) (lf 1466515) (lf 1466515)) (node (lf 8523341855) (lf 140748226920460) (lf 8523341855) (lf 8523341855)) (node (lf 974951) (lf 17181179998) (lf 974951) (lf 974951)) (lf 123154228576332)) (node (node (lf 125906229502117) (lf 1008901982096457774) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124504285601103884) (lf 87970460450830) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 3277077) (lf 891816086621175868) (lf 3277077) (lf 3277077)) (lf 126450682544156)) (node (node (lf 91276186993368266130636814) (lf 9298167921729048674362) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 69825498701903) (lf 7969822183543728963604) (lf 69825498701903) (lf 69825498701903)) (lf 3408225) (lf 8053702684))) (node (node (node (lf 1646737) (lf 126450682937374) (lf 1646737) (lf 1646737)) (node (lf 12416516248) (lf 936845486160740400) (lf 12416516248) (lf 12416516248)) (node (lf 7584211023) (lf 972874287273410608) (lf 7584211023) (lf 7584211023)) (lf 8926396446)) (node (node (lf 3825410071) (lf 1144008871808450604) (lf 3825410071) (lf 3825410071)) (node (lf 4228325425) (lf 7010591487311040937996) (lf 4228325425) (lf 4228325425)) (node (lf 2072701) (lf 1153024869840420902) (lf 2072701) (lf 2072701)) (lf 9060679758)) (node (node (lf 2751782949) (lf 1144013269854945332) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 828740402936217614) (lf 62127843418129) (lf 62127843418129)) (node (lf 3359023) (lf 104459913625662) (lf 3359023) (lf 3359023)) (lf 1135001672419213340)) (node (node (lf 7583703081) (lf 125351037091916) (lf 7583703081) (lf 7583703081)) (node (lf 123709622460577) (lf 1153035863748902932) (lf 123709622460577) (lf 123709622460577)) (lf 3408241) (lf 1035953265466703900))) (node (node (node (lf 43433863667727) (lf 1144037459110920222) (lf 43433863667727) (lf 43433863667727)) (node (lf 33539064504365) (lf 720657313635139596) (lf 33539064504365) (lf 33539064504365)) (node (lf 958515) (lf 103364831182908) (lf 958515) (lf 958515)) (lf 94566926450732)) (node (node (lf 1523858) (lf 9298185928430976794668) (lf 1523858) (lf 1523858)) (node (lf 98531217785703672605851654) (lf 7674728317161321299980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 115457101795695841518534718) (lf 1153040263674527792) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 123154228707424)) (node (node (lf 15637815465) (lf 1035926877858742324) (lf 15637815465) (lf 15637815465)) (node (lf 1761367) (lf 936826793993306126) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 1153035867104346182) (lf 3350935) (lf 3350935)) (lf 98961281417244)) (node (node (lf 837768498751226002) (lf 139646433361996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134155989721252) (lf 140748227002390) (lf 134155989721252) (lf 134155989721252)) (lf 3187075) (lf 810742494416699422)))) (node (node (node (node (lf 106501) (lf 98961281417246) (lf 106501) (lf 106501)) (node (lf 9002857885867424759972) (lf 1035945570093285462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66528037642341) (lf 846759199492243478) (lf 66528037642341) (lf 66528037642341)) (lf 98964972404764)) (node (node (lf 11879456909) (lf 8412499018511429255212) (lf 11879456909) (lf 11879456909)) (node (lf 138551150198956) (lf 675616916093714444) (lf 138551150198956) (lf 138551150198956)) (node (lf 2007269) (lf 972891879459455056) (lf 2007269) (lf 2007269)) (lf 1144013270325116980)) (node (node (lf 2617548835) (lf 95665028431918) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 6789077437138304417806) (lf 14564270277) (lf 14564270277)) (node (lf 3211529) (lf 1153035866164822072) (lf 3211529) (lf 3211529)) (lf 139646903238776)) (node (node (lf 846773498580074636) (lf 102262098214970) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101272279) (lf 87970863104020) (lf 15101272279) (lf 15101272279)) (lf 3178833) (lf 117653516156956))) (node (node (node (lf 598033) (lf 1144016568389681182) (lf 598033) (lf 598033)) (node (lf 1515577) (lf 9298194966416557129828) (lf 1515577) (lf 1515577)) (node (lf 13355992209000642658346) (lf 1153049058022850582) (lf 13355992209000642658346) (lf 13355992209000642658346)) (lf 138547525812252)) (node (node (lf 10182836929063844724740) (lf 9297996777246626889772) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705583) (lf 7674584201973245181964) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577781975) (lf 7674728330355460833316) (lf 16577781975) (lf 16577781975)) (lf 138547391594572)) (node (node (lf 8412526040113757855876) (lf 837768491972378676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232104501263) (lf 6494001589552452780046) (lf 52232104501263) (lf 52232104501263)) (node (lf 3277079) (lf 1153035866433257532) (lf 3277079) (lf 3277079)) (lf 139646432690204)) (node (node (lf 105015240155279) (lf 9298185936127558189114) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641437727) (lf 7674692292762348781588) (lf 52232641437727) (lf 52232641437727)) (lf 3391845) (lf 1026938369496236060))) (node (node (node (lf 7379454317793767374980) (lf 139646433083422) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11585104751533025091634) (lf 104460249186366) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7449927727) (lf 140749300826160) (lf 7449927727) (lf 7449927727)) (lf 138547525812254)) (node (node (lf 5973155865) (lf 963864885774172204) (lf 5973155865) (lf 5973155865)) (node (lf 175926021685296) (lf 828739303558807564) (lf 175926021685296) (lf 175926021685296)) (node (lf 14020088513050138345532) (lf 936839988267057190) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 139647037456462)) (node (node (lf 3825541157) (lf 98964100202548) (lf 3825541157) (lf 3825541157)) (node (lf 14027391120) (lf 7305757407988951777294) (lf 14027391120) (lf 14027391120)) (node (lf 3424565) (lf 7674737355146901635140) (lf 3424565) (lf 3424565)) (lf 95662612267036)) (node (node (lf 797232803100295312) (lf 139646433083468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709555343520) (lf 140747421220884) (lf 123709555343520) (lf 123709555343520)) (lf 3506545) (lf 1144039658134208540))) (node (node (node (lf 81605370723245044590043142) (lf 1135032458745249822) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 68723570860061) (lf 6936642381429482881036) (lf 68723570860061) (lf 68723570860061)) (node (lf 679987) (lf 891817190561988670) (lf 679987) (lf 679987)) (lf 95666437734446)) (node (node (lf 51131384569869) (lf 1144008871808729132) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575462789254) (lf 7674737324360576057356) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140754603131070) (lf 7674692312553558081592) (lf 140754603131070) (lf 140754603131070)) (lf 125351842578437)) (node (node (lf 3959808043) (lf 1135006070466281524) (lf 3959808043) (lf 3959808043)) (node (lf 52232775720983) (lf 972855591146553358) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473729) (lf 140750776680518) (lf 3473729) (lf 3473729)) (lf 1035926877187244060)) (node (node (lf 31339638464533) (lf 117655261069390) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892455) (lf 6936768487716607623190) (lf 1892455) (lf 1892455)) (lf 3416479) (lf 963864884028997662)))) (node (node (node (node (lf 1155205) (lf 98964099989534) (lf 1155205) (lf 1155205)) (node (lf 9002857885867424645268) (lf 1144031961552912470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66528037642281) (lf 855766398747000854) (lf 66528037642281) (lf 66528037642281)) (lf 9060319260)) (node (node (lf 14027202705) (lf 810742496027377708) (lf 14027202705) (lf 14027202705)) (node (lf 4228341807) (lf 828750301762093068) (lf 4228341807) (lf 4228341807)) (node (lf 8523817079) (lf 140751448309840) (lf 8523817079) (lf 8523817079)) (lf 102263507779642)) (node (node (lf 97867676287139) (lf 95665028448302) (lf 97867676287139) (lf 97867676287139)) (node (lf 15638143177) (lf 675618015739559950) (lf 15638143177) (lf 15638143177)) (node (lf 3195149) (lf 1044936275599786040) (lf 3195149) (lf 3195149)) (lf 95660598870044)) (node (node (lf 103365704188044) (lf 8265105217603160948794) (lf 103365704188044) (lf 103365704188044)) (node (lf 1008925627905540248) (lf 6494001592850987663380) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424599) (lf 8053686300))) (node (node (node (lf 1384583) (lf 126450682920990) (lf 1384583) (lf 1384583)) (node (lf 466969) (lf 1135033558256975974) (lf 466969) (lf 466969)) (node (lf 7584194605) (lf 936839992696242214) (lf 7584194605) (lf 7584194605)) (lf 9060319262)) (node (node (lf 5838725143) (lf 94565516804140) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 7231916387398939181068) (lf 8523341855) (lf 8523341855)) (node (lf 13872496543863466164280) (lf 6936768496512700645414) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 117656670355534)) (node (node (lf 96218610196643) (lf 837768494790950964) (lf 96218610196643) (lf 96218610196643)) (node (lf 12322920488879339913230) (lf 1153012773601722382) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 3408159) (lf 103360401997884) (lf 3408159) (lf 3408159)) (lf 94563100622876)) (node (node (lf 104465417232526) (lf 9371981919621785370682) (lf 104465417232526) (lf 104465417232526)) (node (lf 53332690051161) (lf 1153024868632461332) (lf 53332690051161) (lf 53332690051161)) (lf 3408231) (lf 1135024762163740700))) (node (node (node (lf 42334217805837) (lf 117655261069342) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107379) (lf 6493893502061884063756) (lf 12685107379) (lf 12685107379)) (node (lf 62129454063665) (lf 972878685319921720) (lf 62129454063665) (lf 62129454063665)) (lf 94567060308012)) (node (node (lf 14563877015) (lf 8486511174787770613804) (lf 14563877015) (lf 14563877015)) (node (lf 5570601027) (lf 7969840193544191967244) (lf 5570601027) (lf 5570601027)) (node (lf 140754468896956) (lf 8560118009296671146032) (lf 140754468896956) (lf 140754468896956)) (lf 117656670568534)) (node (node (lf 11342766245) (lf 963869284357554228) (lf 11342766245) (lf 11342766245)) (node (lf 16443449541) (lf 7231979438893234110478) (lf 16443449541) (lf 16443449541)) (node (lf 3424567) (lf 8560226106682844512324) (lf 3424567) (lf 3424567)) (lf 1026916379263352860)) (node (node (lf 1466419) (lf 1135024762163740748) (lf 1466419) (lf 1466419)) (node (lf 843875) (lf 846764700942696470) (lf 843875) (lf 843875)) (lf 3424627) (lf 1144040757645852700))) (node (node (node (lf 1187857) (lf 8053981214) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 7969660049559096819724) (lf 4094009373) (lf 4094009373)) (node (lf 2023603) (lf 104464342827070) (lf 2023603) (lf 2023603)) (lf 95666438078510)) (node (node (lf 52228882882575) (lf 810743598491795502) (lf 52228882882575) (lf 52228882882575)) (node (lf 5973286983) (lf 972854491634925580) (lf 5973286983) (lf 5973286983)) (node (lf 141304291885280) (lf 7674701319752812838968) (lf 141304291885280) (lf 141304291885280)) (lf 1135032459349426276)) (node (node (lf 24741897609229) (lf 102259816497210) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 720658413683654676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227973) (lf 114355518275664) (lf 3227973) (lf 3227973)) (lf 1144013269854748700)) (node (node (lf 93091568025198314593337364) (lf 123153356161102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 108203214782563297027211302) (lf 1153018271696814102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539325) (lf 94566053412894))))) (node (node (node (node (node (lf 548875) (lf 963865983540641822) (lf 548875) (lf 548875)) (node (lf 103915996995749) (lf 1008923971792142422) (lf 103915996995749) (lf 103915996995749)) (node (lf 1908841) (lf 7969822184643240591382) (lf 1908841) (lf 1908841)) (lf 3473791)) (node (node (lf 5435957261) (lf 1144052852273938462) (lf 5435957261) (lf 5435957261)) (node (lf 68723570745373) (lf 6051207673089068548108) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121131061) (lf 107762877694020) (lf 8121131061) (lf 8121131061)) (lf 98965106835508)) (node (node (lf 10551960982613777367054) (lf 8412553062806469427246) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7047094345) (lf 6493920524759159963662) (lf 7047094345) (lf 7047094345)) (node (lf 17249042656) (lf 8560172056890246201400) (lf 17249042656) (lf 17249042656)) (lf 126452763656294)) (node (node (lf 90673421238059478307651620) (lf 102262098198586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118761685827734) (lf 792721505279934484) (lf 118761685827734) (lf 118761685827734)) (node (lf 3342663) (lf 118753564786776) (lf 3342663) (lf 3342663)) (lf 1026922976333217820))) (node (node (node (lf 188423) (lf 963872580610506782) (lf 188423) (lf 188423)) (node (lf 4228276247) (lf 1135030259722092640) (lf 4228276247) (lf 4228276247)) (node (lf 128108407095464) (lf 891795195900248086) (lf 128108407095464) (lf 128108407095464)) (lf 125353251864604)) (node (node (lf 12013707411) (lf 9297969755648862617644) (lf 12013707411) (lf 12013707411)) (node (lf 1040447) (lf 87970326216716) (lf 1040447) (lf 1040447)) (node (lf 8523800663) (lf 127554087092316) (lf 8523800663) (lf 8523800663)) (lf 8926117964)) (node (node (lf 125905692565667) (lf 963865985822670894) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285802504260) (lf 855771899660582926) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 3244303) (lf 7674737350748855124028) (lf 3244303) (lf 3244303)) (lf 117653515780124)) (node (node (lf 34637904994319) (lf 8486511182484352008250) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332690001999) (lf 6936804515414115024916) (lf 53332690001999) (lf 53332690001999)) (lf 3342681) (lf 125351037091868))) (node (node (node (lf 1646725) (lf 117653516173342) (lf 1646725) (lf 1646725)) (node (lf 12416614568) (lf 76972458491916) (lf 12416614568) (lf 12416614568)) (node (lf 7315497005) (lf 855780696961564720) (lf 7315497005) (lf 7315497005)) (lf 125351036698629)) (node (node (lf 117657878806662) (lf 1008900880974069804) (lf 117657878806662) (lf 117657878806662)) (node (lf 17047216302) (lf 8560081960708442816524) (lf 17047216302) (lf 17047216302)) (node (lf 1024123) (lf 8560118003799113007142) (lf 1024123) (lf 1024123)) (lf 8926396494)) (node (node (lf 1035923583082487942) (lf 98963563315252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843434513) (lf 7010591488410552565774) (lf 62127843434513) (lf 62127843434513)) (node (lf 3309863) (lf 936853182272372798) (lf 3309863) (lf 3309863)) (lf 1035922479140667420)) (node (node (lf 7583703087) (lf 9372080998813587701818) (lf 7583703087) (lf 7583703087)) (node (lf 1585320401457348696) (lf 1153025968144105492) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457387) (lf 123153356161052))) (node (node (node (lf 9664831620) (lf 123152819290142) (lf 9664831620) (lf 9664831620)) (node (lf 4094124077) (lf 7674485122781442850828) (lf 4094124077) (lf 4094124077)) (node (lf 13577312604388730732592) (lf 855787294031331388) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1026915279751708679)) (node (node (lf 14563942553) (lf 8486529189186280128556) (lf 14563942553) (lf 14563942553)) (node (lf 1630279) (lf 7969849200743446724620) (lf 1630279) (lf 1630279)) (node (lf 14093884496544902529086) (lf 1153029268558086192) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1144031962157006934)) (node (node (lf 12416524453) (lf 9371954894725486215220) (lf 12416524453) (lf 12416524453)) (node (lf 16376332436) (lf 882783598598979598) (lf 16376332436) (lf 16376332436)) (node (lf 3473723) (lf 936857580318883910) (lf 3473723) (lf 3473723)) (lf 1144009971319816220)) (node (node (lf 12148170915) (lf 1144039658134208588) (lf 12148170915) (lf 12148170915)) (node (lf 107598678076771388835266596) (lf 87970997305366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3449251) (lf 139646433427484)))) (node (node (node (node (lf 1204359) (lf 1135002771930857502) (lf 1204359) (lf 1204359)) (node (lf 103916265447573) (lf 1026938370838528086) (lf 103916265447573) (lf 103916265447573)) (node (lf 62129454243913) (lf 7305757412386998288406) (lf 62129454243913) (lf 62129454243913)) (lf 9059942428)) (node (node (lf 11879456911) (lf 783720898397323308) (lf 11879456911) (lf 11879456911)) (node (lf 139100905971885) (lf 7305586270103599759372) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980549861) (lf 108862389338182) (lf 16980549861) (lf 16980549861)) (lf 98964972961844)) (node (node (lf 15033704592) (lf 9371783754641110941742) (lf 15033704592) (lf 15033704592)) (node (lf 14564270279) (lf 7674512145478718750734) (lf 14564270279) (lf 14564270279)) (node (lf 3547567) (lf 891813887597920312) (lf 3547567) (lf 3547567)) (lf 139646903238768)) (node (node (lf 97318390243469) (lf 963872580610670650) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 891800697082265620) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440975) (lf 140753058463838) (lf 3440975) (lf 3440975)) (lf 1135009369000722460))) (node (node (node (lf 1237127) (lf 102262098051102) (lf 1237127) (lf 1237127)) (node (lf 11437512781245633052694) (lf 9372081019704308629600) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 892971) (lf 972859989058846742) (lf 892971) (lf 892971)) (lf 8926461980)) (node (node (lf 1220629) (lf 7896044227642150830124) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 6493992581253686394892) (lf 4228341807) (lf 4228341807)) (node (lf 974935) (lf 140753058922600) (lf 974935) (lf 974935)) (lf 125353251864652)) (node (node (lf 6641602578041397330052) (lf 95665565597742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232238784583) (lf 1044923084010487822) (lf 52232238784583) (lf 52232238784583)) (node (lf 3162391) (lf 1153030368875036732) (lf 3162391) (lf 3162391)) (lf 7516438556)) (node (node (lf 91277957943850287122169894) (lf 9371954898024021098554) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332689936415) (lf 828743701471100948) (lf 53332689936415) (lf 53332689936415)) (lf 3473761) (lf 138546787237916))) (node (node (node (lf 1384601) (lf 7516831774) (lf 1384601) (lf 1384601)) (node (lf 101716906541208) (lf 936845487771353136) (lf 101716906541208) (lf 101716906541208)) (node (lf 7584210991) (lf 96767761416240) (lf 7584210991) (lf 7584210991)) (lf 8053309445)) (node (node (lf 5972893719) (lf 8265105209906579554348) (lf 5972893719) (lf 5972893719)) (node (lf 4094107697) (lf 7674674273965792755724) (lf 4094107697) (lf 4094107697)) (node (lf 14020088513050675347548) (lf 7674701309857208188966) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 138547391594574)) (node (node (lf 3288670247) (lf 963869282075787316) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192721) (lf 828740403070435342) (lf 62128917192721) (lf 62128917192721)) (node (lf 3440943) (lf 140750239793214) (lf 3440943) (lf 3440943)) (lf 1144008871808172060)) (node (node (lf 7583703057) (lf 7516831820) (lf 7583703057) (lf 7583703057)) (node (lf 141302345441441) (lf 972858889547218964) (lf 141302345441441) (lf 141302345441441)) (lf 3441009) (lf 125351842578460))) (node (node (node (lf 81604190059559036492267526) (lf 1035953265466703902) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33539064504349) (lf 6051198665889813790732) (lf 33539064504349) (lf 33539064504349)) (node (lf 974947) (lf 103364831199292) (lf 974947) (lf 974947)) (lf 1135001673023848492)) (node (node (lf 33537050976269) (lf 9371972904725949218860) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 882782499087351820) (lf 127008023060679) (lf 127008023060679)) (node (lf 141304358953151) (lf 96763332231216) (lf 141304358953151) (lf 141304358953151)) (lf 1135030260326170720)) (node (node (lf 15637881001) (lf 1035926878395613236) (lf 15637881001) (lf 15637881001)) (node (lf 48934106587207) (lf 936826794127523854) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375425) (lf 972886377472131142) (lf 3375425) (lf 3375425)) (lf 963869282075574300)) (node (node (lf 1482805) (lf 139646433427532) (lf 1482805) (lf 1482805)) (node (lf 127558718357668) (lf 7305658333195195957270) (lf 127558718357668) (lf 127558718357668)) (lf 3219847) (lf 837764092583575582)))) (node (node (node (node (lf 172037) (lf 963869282075574302) (lf 172037) (lf 172037)) (node (lf 9002857885867424759956) (lf 9298194958719975735382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62129454227529) (lf 846759199626461206) (lf 62129454227529) (lf 62129454227529)) (lf 98965106622492)) (node (node (lf 14026940557) (lf 783720901215895596) (lf 14026940557) (lf 14026940557)) (node (lf 138551150149804) (lf 675616916227932172) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443547829) (lf 114359947460688) (lf 16443547829) (lf 16443547829)) (lf 102263507484730)) (node (node (lf 2886000675) (lf 95665565302830) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 7010438366023221690382) (lf 15638012101) (lf 15638012101)) (node (lf 3227913) (lf 972878680756518968) (lf 3227913) (lf 3227913)) (lf 1144052852743716988)) (node (node (lf 103365905588388) (lf 102262635085882) (lf 103365905588388) (lf 103365905588388)) (node (lf 14564384969) (lf 1044923084413141012) (lf 14564384969) (lf 14564384969)) (lf 3211601) (lf 123151745384476))) (node (node (node (lf 79791760605869320014184452) (lf 5235114014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 466997) (lf 1144039658134306916) (lf 466997) (lf 466997)) (node (lf 7584194661) (lf 828752502127525924) (lf 7584194661) (lf 7584194661)) (lf 139646903238684)) (node (node (lf 12147925139) (lf 9371783753541599313964) (lf 12147925139) (lf 12147925139)) (node (lf 69823216705567) (lf 6494001588452941152268) (lf 69823216705567) (lf 69823216705567)) (node (lf 139654554501334) (lf 936838888755429412) (lf 139654554501334) (lf 139654554501334)) (lf 138547525812300)) (node (node (lf 1368103) (lf 8264979113515059462196) (lf 1368103) (lf 1368103)) (node (lf 12322920488879407095878) (lf 7010510423617259749390) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 3326231) (lf 972880879779774524) (lf 3326231) (lf 3326231)) (lf 783720896249823260)) (node (node (lf 105015105872015) (lf 1035930176393625658) (lf 105015105872015) (lf 105015105872015)) (node (lf 69825364418591) (lf 7969840197942238478356) (lf 69825364418591) (lf 69825364418591)) (lf 3424613) (lf 1035945568885194780))) (node (node (node (lf 1006739467) (lf 1008923970718318622) (lf 1006739467) (lf 1006739467)) (node (lf 11585104751533025091626) (lf 5460875833932270125068) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8523735119) (lf 846777895753318456) (lf 8523735119) (lf 8523735119)) (lf 810742499852582956)) (node (node (lf 10268893333) (lf 963864886311043116) (lf 10268893333) (lf 10268893333)) (node (lf 175926021652528) (lf 8560117989505461846028) (lf 175926021652528) (lf 175926021652528)) (node (lf 114852565098911132447113276) (lf 6936804530807277813808) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1008923973335646294)) (node (node (lf 3825606697) (lf 1135006070466002996) (lf 3825606697) (lf 3825606697)) (node (lf 15034097808) (lf 7674692289463813898254) (lf 15034097808) (lf 15034097808)) (node (lf 3473717) (lf 891820484667686980) (lf 3473717) (lf 3473717)) (lf 95662746484764)) (node (node (lf 97318457409680) (lf 1008923970718318668) (lf 97318457409680) (lf 97318457409680)) (node (lf 140752589619360) (lf 1153049057888632852) (lf 140752589619360) (lf 140752589619360)) (lf 3539313) (lf 126451354222620))) (node (node (node (lf 95667176464518) (lf 1144039658134208542) (lf 95667176464518) (lf 95667176464518)) (node (lf 4094074925) (lf 7010429357724455305228) (lf 4094074925) (lf 4094074925)) (node (lf 111830139851395718072385586) (lf 936853186835775550) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035923580733145134)) (node (node (lf 1279055281468375052) (lf 1144008871808794668) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 126458200121478) (lf 936825694615896076) (lf 126458200121478) (lf 126458200121478)) (node (lf 17181958334) (lf 846777891189915704) (lf 17181958334) (lf 17181958334)) (lf 125353251962980)) (node (node (lf 1417261) (lf 1144013269855240244) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 78071634558990) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522881) (lf 1153049061244076102) (lf 3522881) (lf 3522881)) (lf 98963563118620)) (node (node (lf 33538661720085) (lf 117655797940302) (lf 33538661720085) (lf 33538661720085)) (node (lf 57731273252903) (lf 7010555464011580047382) (lf 57731273252903) (lf 57731273252903)) (lf 3441021) (lf 1008900880973791262)))) (node (node (node (node (lf 1220741) (lf 1135006070465789982) (lf 1220741) (lf 1220741)) (node (lf 3825623079) (lf 1135024762164019286) (lf 3825623079) (lf 3825623079)) (node (lf 128108541542600) (lf 855766398881218582) (lf 128108541542600) (lf 128108541542600)) (lf 8926117916)) (node (node (lf 1543675923) (lf 810742496161595436) (lf 1543675923) (lf 1543675923)) (node (lf 4228341791) (lf 846764700271607820) (lf 4228341791) (lf 4228341791)) (node (lf 8121147495) (lf 118757993971800) (lf 8121147495) (lf 8121147495)) (lf 102263641997370)) (node (node (lf 1351717) (lf 95665565319214) (lf 1351717) (lf 1351717)) (node (lf 51132727140421) (lf 1153003977508569102) (lf 51132727140421) (lf 51132727140421)) (node (lf 3244301) (lf 140749837140024) (lf 3244301) (lf 3244301)) (lf 98959536406556)) (node (node (lf 1433647) (lf 8486466146488078221370) (lf 1433647) (lf 1433647)) (node (lf 68725987057741) (lf 7674638249566820237332) (lf 68725987057741) (lf 68725987057741)) (lf 3473751) (lf 138546787221532))) (node (node (node (lf 1646727) (lf 7516815390) (lf 1646727) (lf 1646727)) (node (lf 991289) (lf 1135033558257041510) (lf 991289) (lf 991289)) (node (lf 8389501029) (lf 972868789715271718) (lf 8389501029) (lf 8389501029)) (lf 9060335646)) (node (node (lf 84023517438318590189256710) (lf 94566053675052) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216607263) (lf 7674638245168773726220) (lf 69823216607263) (lf 69823216607263)) (node (lf 13872496543863466033208) (lf 7305703377987562766374) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 117656804573262)) (node (node (lf 127005338427555) (lf 9297996781644673400884) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 7010555459613533536270) (lf 1712209) (lf 1712209)) (node (lf 3440927) (lf 140750105575484) (lf 3440927) (lf 3440927)) (lf 94563234840604)) (node (node (lf 104465350049934) (lf 102262635364410) (lf 104465350049934) (lf 104465350049934)) (node (lf 53332690051153) (lf 7674701299961603538964) (lf 53332690051153) (lf 53332690051153)) (lf 3424615) (lf 1144031961552699420))) (node (node (node (lf 80999653353768227677749252) (lf 117655797940254) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819325107) (lf 6789041407241773760524) (lf 12819325107) (lf 12819325107)) (node (lf 13577312605488510992464) (lf 101165807927352) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94566926106668)) (node (node (lf 10805780629) (lf 1008900882047959084) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 846753701934104588) (lf 1613893) (lf 1613893)) (node (lf 140754468896956) (lf 1153022671488221232) (lf 140754468896956) (lf 140754468896956)) (lf 117656804786262)) (node (node (lf 11879653543) (lf 9371909858729212428340) (lf 11879653543) (lf 11879653543)) (node (lf 14564237461) (lf 855762000700489742) (lf 14564237461) (lf 14564237461)) (node (lf 3473719) (lf 1153035866970128452) (lf 3473719) (lf 3473719)) (lf 1035923578652311580)) (node (node (lf 434227) (lf 1144031961552699468) (lf 434227) (lf 434227)) (node (lf 1876069) (lf 855771900197453846) (lf 1876069) (lf 1876069)) (lf 3252619) (lf 8053981212))) (node (node (node (lf 1140973581) (lf 138546787516446) (lf 1140973581) (lf 1140973581)) (node (lf 8389107757) (lf 666609716973174796) (lf 8389107757) (lf 8389107757)) (node (lf 16510779570) (lf 1044939577892864062) (lf 16510779570) (lf 16510779570)) (lf 1135002772535476270)) (node (node (lf 52231030431767) (lf 837765193303277614) (lf 52231030431767) (lf 52231030431767)) (node (lf 7047028807) (lf 76972122931212) (lf 7047028807) (lf 7047028807)) (node (lf 17249059068) (lf 855785090444673080) (lf 17249059068) (lf 17249059068)) (lf 1144039658134208517)) (node (node (lf 26941055082509) (lf 963872580610654266) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038389123694614) (lf 6789077440436839301140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3342661) (lf 140751447752784) (lf 3342661) (lf 3342661)) (lf 102259682131996)) (node (node (lf 93091568007182266614972436) (lf 8053981262) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 128108608413863) (lf 6936804516513626652694) (lf 128108608413863) (lf 128108608413863)) (lf 3359103) (lf 1135001672419213342))))))
set_option maxRecDepth 524288 in
private def p21719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115c6f9413182ba04c26e4c01f1b91372e00f8dca828300c40a041438062050a0a2c03102890526018814885e700cc17942f180660bc217ac03305e90bde01982f6828f00c40a34069803a01a2033c01d00cd02e600f80b880f700b403d40c3805e030a063c02f018d031601780c480ef00b403b4079805a01e2060c02f018104be010812e826b008409a4133804204ca172c02305c936ce2638db29cc700b47314cbd9b8a3152479c0bd1869226647981c703962262479c931038623ca5faccbd19ae08945fa4e63812201e2730ce6107660ee44304e6190a60edc4fc4187888204840c34e5f80660e1a5c6c3410675044e073811295432a845c680f118f531d663a8b27066231da2f9c3dd08aa12b472f45ad8b5a17ca72fc13907f5158626385609cbb122421f84d1898e13422a5c5d30a95396e2ae85f69b2f365c1694cc38272330a6ecc1751c79134e26384d29b5305d46d4456189a237642b045918ba6164272cc5fd0a1e0b4272bc1e103f516e60fd85578b72174c2ab4e5582e6099c71e4e5383be08dc115454f88aa12b409c854f03611536300854c9c93392401b4a81803e00740118a8107c229e2728c3570add16fe2df85e70b1d17b62e985b88a2f177c28b80368b6f16dc2f385f68a5f17b429745db8bea176c23b4e4f86ee1afa726c5a10a5717bc2954e4b83c207f2724c51d0a29377e04f80be914f08b4302855d8bce1572375c27904fa229a2eec5e70bba11da2a9c5f50aa5168e2ef85a28a4717b4291437d89560df46ef83f88a3b17bc28e45a58dd21bac02a43938726146601b85190b491c0e380870300a9391e6cb82d09c8b0a046364e43888a09fc26a44f3896213ca119c4af046516762f3859c9973357c1f08cb88b2716cc2c9456b8af215aa720c55f0b83174c2e0410f89960acc08745ff8996078c15882528ac317fc2b084e78992139c23882529c7f0d5c2f84e3d89960a6c0874e3b80a6076a26ec4dd08f609822d6c5f50b591636300858c9c730af46d5c4c91b5538de04780789c6b070416a4233817a08ca719c2e907f138c60868c729c5f10242304e2d8742111c02e832a9c571084714c16b049d389e0e182d49c4b146401b4e2382d2109270ec39507111a4616084f68b8f112c27244358b8e10d2288c81d0d22144470e82a51aa1388625984f0820f02f403681069bf3131c25384e88d23387434786911c3e098440e8df90ef214444a48e21051a25e41d282a51a9938864a487790d1e229414b806900ba13ec57482ad12f5387e0f58dfe9c3b096c70e8d9312f138763bc825b0a220a0469e8e1b874a2522285c50b0be538661a184629c2f11ec1b34e138582098423e84f889d713242754df99c2614446fc4e1588ae13aa709c9630ef238261d089489c0304346564c1f8be617d42b845b1817a307a286c50d0b6137e60868ca492df02a406348fd87460f220ebc49106cd074e0eb804b03a51446288895d12aa0ed440e4511903a37d44bd84b309f213c414c82c111fa2554704806d08b6258c27d897312f2071c21c851112de37e44a4496f898e133c700848103d611fa288c5f10be61444285854d0b9a06c423081370272101c201896e9c23116426484a90576139a707c4c9099e3794706c4c9094a114427343fd87ba0ff2705c39507a938261d7881c9c0f0b042794e0582c605741f645c38a22170c21a4e03873601526facdf512a93806348868f1bff03ac0094dfd891e13826fdc28d032d37e61d287789bef072c2304df5877220726f9c4a7076613922c4c5d30b1137c62f985f50b9937be6ca85ca9bc310f46f084610a9a18042e54ded889637ae26484e69bd3072c2314de7891e0fb26f2cdd90bfd153e1fd854f1bc7179c2df4de182e207140d74249849210d26efc5c10ba6167a6eec0dd0181139626484e49bb7124426d4dd98c0217c22a8c5d30aa114662e48518843b00840ae81190265084e109847b0439029e053847e9baf07941304dd588fa0e126e9cdd31886056c6294dd382ae05646314dd1803e038402a4131823204c26e7c499042d37366e68c890602326a641cc8305f60be46424c8399160c046414dcd860e0c0c6424dcb814a02e26e4c0a501c202e26e3c0e502113716657845d1939370e258847e9b83096c0764dbf81260422032c01d00c936f60ae8031023205122b1c03102be051a29ec5630bea14f2276c4c909520af427644338be214442b085d904a610cc23b442b885610bc23b82530bba179c2b243578c0215821a9c353009a0d5a195c341065536ee1a083c89b4f0f6c24684411b4d36e611b82d28a6714cc2ef85268aef182c16a850f8a1e15da6dbcd950b5536d605e81029b67122c222828309a136ae25484e89b4713246d585110be2368c2b1850b0c0613a42758469085213426d1c25508da368a6d8c3b109920e8c6d585110be2134c234846d09d209546d7c6031b5b17d42b14dab899215842ff825508e213a26d4c1e104a5369e09083e69b4b090c1694da384ae10bc2684da1862e10922e2c5230bda1652124c5f50b89091e124804f048d367e241844309a136761c784a11b37121c12184be9b33070c22c82ab05a2139c6cbc56f1b2b18042ff4d938922138207cc27d00ba03e2087c1e304a504360868049021d36461d382e9066d1086024804f03b5107e20f80530841) (q (ReplayFast.packedGroup 6 0x217c126885b047e103468a831b1a4512e606e8e211d0a0eec17a84b906b202740488ce9066a2d0a25cc0dd068a3d4c64e40dd9ea603741a584b91e8a013402981d918a912e606e834b1ea638847ad805100a609340628c9d06320c6c62a8f5919462cc46578c6517da12e407e837510bd3d6e06e834b1ea63d161dd8c55193a3d0e04e835a8a4b01241ce40dd9ea6388429283bb18aa02547a18c9d0782328c06e81d91927014c0d9c04f073903767428f5909ee2cc40d98c4119260e7407480dd18ca08945f64c9380a20c7418780c5195e324c5f683f701fa0dec42d4f43812a3a147a28b311e8613dc0d98c4106b6014418d830d063203146578c9319462fb41fb837301fa216a292cf53077614941a78c55155a327403f8b311e8b3d647a145259ea638847a28f5b155a2cc47af8c651eba1492778c04f1de1149602b80710a4a1474031817703a6108406284f717da06cc1128c409ebf015c0b58f5d00e2149428e806302ee10841264f5d81fa25bc5f64f5b811e01dc7acc1b509ed3d5e18882f49eab11e41b34ea381ce3a8c073839c9ea70eec0864f5186ae3d3e2b782d29e9b0c742124f4b81d209327a4c3bb06a53d1e0548ddc9d53026475481d89e8b0eec0868c549e8702741ac8f4180a6076279fced1183e3cf621c848b04f61342249c49309c13cee1ae847e9e7302b423f4f37813e02ca298c0b30a6216ca105c20b01713cd60ae81409e670fa42134f319dea02ca797c50519013cb617882f3096a0e22795c05700e20184794c51d0a493c9e02b807289cf022c03c44cb8ae215bc6d68d9509cd11ce2658473086a159c30384e688e711bc2398f259bd63c8e6d782529e43077c11b81fa9e3f15fc25e4f1d84d21df278dc4291bd53c660408c4a81c30384107824e9e2f020c5904f1581c2086a789c05100a60932787c04b1e1d3c4623e83889e1f01241264e0f8906383a252c4a51c1a390c786c57f0c093c2e132827704f21cea44dc27f04d609ec44d4f0984f20b4a783c44509a93c166f284d49e0703640624f01811a01da298c52b0a613bfe2aa81fc9ddb0a947764efd8682276277dcc1f1da13be64b78bde9def120c2694ef58a4214b2779c1e104ca0952778c04903b13bbe24e84e89ddb02f42578ee49dd708dc62c4ee985023b9e22184d49dcb08dc771c1df04593b864ca8341130d3b7e24e8ec89db7126423f42bf857e3b6a76ec2710b693b6e22c84ea8bbb127c2ee4ed9824207ea720c4431c813b5e21f844511d13b5616084f89da7251c1a089529da309ec6dc4ecf847e12fa766c25d08fd3b2e1408c729bbf125c6ef4ec9899e37942744ec7817a03146194ec5896a11fa761c44313c1153e036854e9cdb122c7364eb183c63ac2760c0d701813afe09683ec9d7b04e40d74e41888a22f2256c4ad027217cc720822a9d770ac44e145e588b6179275cc40708053ade28b85269d6b01b422d8b8c9d67120c6c84eb183be24ea757c1e304a93ab606e80c49d5705840a34ea9809e042a753c40707d9332e09c8cca9d4b13bc23f4ea3809a0442750c10d19413a7e1b38365092a0b9274ec1c305a13a6e072824c9d330a0426a4e9780920d6a74ac1e5042d3a4e25984f89d0f0ee47434e9181b203026ddc3b11b75144e29585129d1f04b41f94db78516138212bc26702e6095a1e3c4e91b6e0f1a746c25b0589172615b85c89d17079423f4e89887e12242674e81893a3a02743c2ad1c293a1625884f09d07111413f84d09d030ab42744e7f871e0f1a73ec10d190139ee20382e7080139e60368b609cef37942684e75826e0b9c20243c5873e36441a083c50bf539ce2688e3f04a939c625884050802058c2134e6f88f20e12736c28509ad15b6170856d006d39ae2c285e09cd308d410a4e678a16178a732c0a91c8b036c060442382de108a721c485081612f2719c16f0849378605380b89bbf04b410a45df8bbe363a297c52f0a1136c624a83ea9b53123c1f54d9982c606e26c8c39f1b13110c26745bb868216ea300c09b02150f1628683c48beb02a406045ef887e135a0b6c16d0849179e04780768bcb05c421a45df9a4212e46c44107854a041a1bec3dd06f910b60e28de0885710b421545d9899236622a7c3dd0a9d174e2558e328ba30e8c72245c984ea36c22ddc4531b2116d62658da88b67009c6ef45a9898e390a12bc4cb04ad0f8e1ed83e28163005c05843f987ba0fe2091c01902450b8600d82e080c70054031405f802a017a030c01500c102fe01380be816b005c05a406f804a01ba039c02500e501c6012807080eb009403a413b805204ea059c01701650bb601582ec85d700ac17544e9899213a21fdc3dd07f5169e2fa85b488ef180423b45858c0216ea2acc6010ab114862e485208a53172429445838b9216122bec5df0af915e62ef85828a8715e42a1458b8b66162a2a0c5b30a8114ee2d9853a886b174c21a459b8ba617422bfc5e70bc915562f385548adb15b42bf45878ada169a2bdc56d0b35151e2b685868a8b16a42a3451b8b52151228ac5ef0af511de2ec8476806f146c01b45138a2a00da284c513006d002628480089c2b132470a42538996094a12ac4cb04a9133e26384ce89af131c26b44d5898e13526cfc4c71b3d0f961ed83e487cf0f6c1f34ddd805e377271bc02d1c6d25be017896e9be7) (ReplayFast.packedGroup 6 0x10e47ee4ec188723f626b7c49d1add13b61db84ec8147028c7604f7b88ae3dea7a6c16f1e9906ce18e81b2885b113c2164f9588963e52795c07f1e5512e606784b89fe70ec471c4e43893e390a75ac3af1d6904ce0b481329fe30a2c6eb4fbf81ce3efa726c1691c993fbe2598ed487c710dc1f145d388a6174a793c07f1e4d3c660418f189e2f022478b4e418872390276bc4391dad16ce06585b28ea70b1c3a94fed896213e2747c4971d1d3f8618582f09f1b0c2c1794131804204c2087c2b31f1a043a14ec265038e0a7272cc27b038e396479e41e983d23f827bbce771f29395e2438e56853b0a747bb85b49fd710a42178f249fd305841264fe7892a0fc2039c00700e50fa60b58ef1049904ce1f481329fcb0f041998350812b02540324fe39ce2107a7f0c1e700253cd608c8f349fbf09ec1218e5d1cce390a7bcc2671ef13f760e58e831fb737c42314fd9838e11827ebc30d05e53f5606f81088a4b01342924f678c06150e6d68eae89db3d9c2a1860b09d93f461db8fd09fa7023403c4fd19c723d9c7e7c5410c112f1657480f1178935be241875c96eb2dd46bc83311add3cde0658f368af33eec19785789f9b0c8c078806180ae01fc0304fcb809e012c0844fc9861e01527e0c0e91f813ef604980668af316642cb85790a3a3ef417d82ea9f8f05bc02a4fc581ce02340884fc380ae01fc038457d861e0bc2170c3510b3216542be852305c2001c03840c38146030a7e0c16f049d3efe18c83cd07393ef600380609f770bec19783509b93176c2de83fc82bb083c6e4412f82ba04ba712c0171c493ee624884de9f6f007404980548b030c641e5835a8a2b0be416d82eb05c214542c045b584ca0a742da4fb589061342799c4a9054e08dc7238dea83170a3c2494185830a10bc0c54e4d862e3cca059c0d3016639341c84fb382de059c1f64fb1832e06747d7c09500cd3896712852d0165022e04580769e2b091c78a824c9f5b00e40334fab82d609327d4c535017d3e9e0258049049d3e8e0288053049d1f5e06c8108817302e41b347cd881a10543e647cf81ae3e8a30bc7d708161f3a30ac6150c2e01523e8c7d10fbe10243ec4fa5876621224f8c3b913e10f8624683e103f53afe225849d1bd5146624b8ebe83db14641c8411b823607b27d1c0a3017104be08c812e9f4307ac1304f9f87e605a41f5491186960d144884f9d81c6372a1f1c48507c53e6e5968be901f631f27ccc09902253e5e072824e9f2b12a46f54f939ea617823b0c1e51db50b1e16387609f2312d476d475d9cee13922e9c3dd0ba50b1e16384a30ec51d466258c77059a316a308c0bd17d10b1e3088759058e1d9c3a8871d017a1d8c11f8757076a1d74277875f9866348406dc0db01891d763ac8763047e1c7405e825f12de11fc60587558932091a3a8c2c70ece1d543a887628eab112427c84b10ebd1d463088759058e1d9c3ab8f6d09f212c43af823f07ba103425e8e6b0ba51cde2c285f08c23184422687568c2318441638767096611fc39b8f710eca10e43aa8763093212543a8875d1e7a10547c7c5f90b36117a3aac75506861d5a70fc04901811cde3ad8737068a1d5a39bc7570eb61c741d783530c27043464c46118c22184c70f42c7858e1d5c1dc871c858f1cdc3ad8f710eca10e42258f6d09521394301850b058e13427b4c41509753d160f883e4858f180c13d82c70ea11cde254876308963da427286030a163d143b2860b0a1e364c131828d05161cdc3a881cb04860b627c6c56b0c1637aa7c5c2a71bd50b1e0f2850b1f16138c16382609f173db41448e830e6d3e267b887649f0712ec73583f89ee312447b84f819bd610c41294f719eda1d8c26d84fb0ece1d8424e844b09c2098c7b8875305160a343a8873704863e0c7c084071bee3e1e25e8f858afe173a7c1c1cb04863e0c2b982d1055a1c727c1cf6d0aaa3c827b8c263089612747b682a11bd6181430185551b5a3e0c20384150eba0fb408f8e571ee21d4272bc2431cad3e0e302857f0c0e166c7b68df7097a1cdc1218f829bef10f46fb4f7d847e12f27b8cf7d051e3dc27bec26305423df4129843d03c21cdc7c1c28f0ea13e0608f812107da1d727bfcf0d1bd504d60b4813488ef077c23b4f7d88960a842394f7b85d237cc1d986070b220cda7b6cf6d1ef61d8a1bec2e906f93dee24084870ea21384131828b051e1d843a9873703963de611f829b1caa3dde72882d08b17162c2ea4f7583960b427b9c17304a53db67b687649ee305cc39b4f6f880e07042304f6d89061d8a7b5c4fb1bb53da61d8871c9ecf0af46da4e698c0e18142f6857f07ca12f408f8e689ecb02f45f64f6388fa08527b0cf590c0d15de15685771bd5245e21c8e99074a0a042688483122d3d7e2a081029d3310e474c4f5d825a065a7a2c4391e8a3d722d3c5a70b993c7e78f86049ebb1d8c2418d910ea93d6e20a83e51eb612f21f1c41507c53d6e2d385e29eb3166c2304f539b2a13927a4c48b04e213427a2c3a31d3137166f784e499d309ac26a40ab815611fa25cc09f016903767a98cad1ea6388474283bb01ba12e46748c9d1b8a0f0465181b383661092674ce211ea612e41dd8ce919460ef46544ce99d2e0e7225cc0dd1ea63d2464e8dc507820c7465140dd9c423a1406e83a7068a0ebc25c805100a6))) (q (ReplayFast.packedGroup 6 0x115c09d87ae845b08b428d84e1092208b61168ddf84d63d3a116c23f0c16143c159822d20a60b4a116c2b3047e182c28790c9090a431c302855d0566078c251823f218a126411680bb0afe146c28c8e8f05c6101c01184c3071a3c5413486351e221ef46ef838f1e1e3ecc3e48dd11c053c56305850f056642c41684f119d1e008c09684990c6a377c7d98f111e29432630290c50afe3df420385190c0a15fc159823f0c16143c863900b0fc204ee134813aa18f1f4c13482d29bbf07a46ef50c58c16143c159823f05a6430e13482650ef543061a28462a17f112c22f507d887623027b7c45f20fa0ca2701c49506d60d9c1718e029ebb14647b78f5c82670d9c1b5839905c9046608c8132a17b110c21a50bb85ca0daa7f2c4871fc90f8e1f18f6905be0e341b14f69890a3da285cc57f1f0127361a2834b139925061a5894082470c541b54115822a048a85bc23f045942d61c484b51f193d3e25184831ff1390e2828dda8a8b10342e9451b84c604ee159823f201a3d3a091c5450a3604ec72181229ff3078c1598ff8a16712d420150b183823d72771c23b1dc510b62068139085942be71f84d68b4f10542d34eb99d7208aa7bbc44b1eed41562589054a15b10e42674eff9dfe17da087c173021d39ee22f8e7b066d0ff61fe859e9bcb36246f28df2a15736f40dc50a79e8e0e2a0c1c40d07f105f60be81830869427624e85c684db0adc1364f25856a11640ba8f248b87116c2e14a2388ae0ee42724951882a288a4a2c94512c20d0c4a85095896611fa832c4b320c91766121849d0bb1081e103847e9d7b05c40e18ebc983f008400f821a81af307c84a40c381ae030a848c0bb07113e961558fa491c7429c47144df8a0a137a471c8e305021d0a46fd09111be070c4955099a13a24dc13d89ac92cb42644b282790f9142a62bf906aa14f09fc13e87c89ff33fac7fc50a584d20a6c7a84fa588b237aa4f8c9f1076e3e924f8c9f110ad428e22584391ced3c261218f08a1430a04269509f85021e122ecc2770bb13e062b286051f014276135826512c9018e02b807f00c513d625984f49e8301347a0509b983e0b4a84cc28104f61dc284bcd4116b603f460c509584fe12ba849ce671d393a9e08f848f1d4d42460e581c7112514be29780bea09f0a2c827447788ee3a721f2c24307c911de23b85e0a11f0b041304477894611da845c1c7211542362f484ba853b090c14e508b889e118a844c02300420fca843c2a505ad0f9613b83e4a09f0b046eb4ecf854a0b4a74ec4a31d9d17761ee85dc895f0a8c74e443382e2070c827442b84d6131c14d81e3095e10ac21984d0a10b07a423f5083876a25626a4c3431a9142061838516a0ff31ec12d8c6ca0fb101c16f83eaa0f7133427f5079806200cc2025039889240e2665c2a3199541ce1529072a0ef1fec0e1880a9d1723ec0e188a2892f125c7455075854a3dd2839c28105a50fee224840d093e0fea838c4b307093dd67418c1f1ee941be6be83d1194941b61668c7aa0d7103424f84bca0d310347604f7584fe3dd2833c343064d419679c80eca0c70a6c7574e5787ba114c21a45b9889a4182238c2651cad0f9621e8121082a3d6c1f284710b7141861a1845e8b4f0f8c2d3845ea0bf10847d54f1d84ca3c7282ec449081a407a0d7c5510b3606bc2308eb9826e3ae2802c1e72009416e2588402a0b332ac59780fd17d53de60e58f78a0af072c16a4f519ea23aba0cac021003a065282ac1370805414e13482670e9941467d38dc6a09f01742238188824b3ec40928dfea09b111c21a41d182d60742825cb0501fa2df2824cb2517ba03f4637504781de03c4636480f90fe071c407504596562f9c07e8ca4a08731845ed80fd164541065be8b9501fa2c1281fcaa914b603f4542503d84f2207a81dc2891bad38662268e18964331445ec80fd1641408609c9020a07310342305037847e08dc4bc50359b8e012c74d503384fa1ffa51fc415147d40c67788d0c9eb710dc7ad502f8ab21782816c437082a0f8c2d384608af700dc2bd8350a05701340288108a053101c08f83eca04f08fc11b897aa04b04c40dc81bf02ca405a2c2c5850b9534662108d0d81320422626cc5d059a3132603cd19180e0dec6864135827e047409a8402a04702740ed4dd59baa37766ee838a9f3f3e7c21283eaa043127c224840d07f639ac25e501f9bee40767c28f7c862f06341f683f3062e05b280dc24d043140660df9017811e076a1fec5c107f937e615683b71bf140561538f949ec711e47b15013838e3d82808c489201e3e14805500f882a3b02806c4a91b2a0d5c6f584311c79402e20a8f7c9e37127424185710ade142c6ca8f1b09a13b062278ec09efb128c7be50098042011400f8043049a084a803cf1504294016092811c8bff134471f85fea0073d8424e82cf200310547ffcf1f1d7d3ff60b784269ec3112c21b8ebf082a3d827fdc44b04ee072c799418784ee070c0b881869ff309ac26885f106ae0a842548e3d086239da7fbc31105e138be0e38e2e9feb123420a8fe49f0f3e1c2304f0d85763f947868ebe9cef39dc6f54edd9e9238fc76e45f3881217ca7b9c1e104de0952136c1e104da3dca7f2c23b094612f26e4c3dd1b913dde21c8f768af3021c2bc4107876a041a087c4a9021d3f761828fe49fb3) (q (ReplayFast.packedGroup 6 0x23846a28c25090608a411383791b9125ce1d783a710b924be497884f075627d2497c9fb0f563dac5008281109e04144e788f1a1ea367a43ec3331e550c3618683548fbf00cc7e4470b8a0a38022a3c5051b050bb68539070820b27fc082887d075e0eec4f481b186a60d043094105820a21a2039cf8d070d00de01b85170a8e149c03982ec835b06c421881ac8e13091c681410590fa23c4520810514861c2c38487df13d20e946c548f19bb61c260828a4310fa1f7c38584ff055a36ac3018dad0e1226fc497897303160a2c478827d13d201a402e8ae0925f0414521887d0fbe0ab43858dab0c16143c13c8db8925b09d46d1470b877227fa384c2571de623c40c58972820b26ac7b58a4113d2110c4ff870b0e1221f408288e109f23bac14c897304f6122c26885f106ae3bcc49689bf125e096c0368247046e2d12470c87d13fe12cc2778a1912de0ed447085b0935727fc7108e85143228ec17b82e910fa25bc1da80bd184d24b614c82c11d8226fa082c07900f627fc08288e1854a21f2082ca410122023443e806b1d0621a408283b51c162862082cc7d058226fc1358eaf0ad215040824869a03621a210bc21713560acc434c8690a0a1f1c6ed8a2a90d32384512886913c60d4c4fe83431e4521a6434892d0a82388450480bd02060ed44fe4f23842e1f1c515810d18d631dc26c8ddd81da13bc79c47c78f8e085c4d582751e46278c1d28ddd09a93c8e22189e29dd712648424ddd8be20d5c83145618ac237742368f229bbb37ac2348560945b0acc7ca4963853e3dca496c569042e26ac3e3826920c5238610b89ab04d21f1a202c43909a1100e2028ff70805140611b8c56842f085c12d87c71bba23844f1806900ba1f1c086827d153d085e10b8a2d0f8e406c6ee88e1021a09f4633850114560a2c4b182471dd5086e0868bde842f085c6ee88e1144a24b40e2901b021a074c6234217a036085c827810d0a0e320210bc7c71bba2384512901b021a072c62380950842372c55041678932086c10b81671d35406e15288689bbb406c6ee823712c5406e6ee82470f8e440c515828d1bba406c4b14501899a138c2808c80a20737744b18869144a44061528f3e9cdb0e942218e6c99870ae466150ff854a3b4287ec50f1da1406e13c810d18ad3d761518e589bbb37741448d929c63166c7ae4ddd9456141c6ee8e30824b0a2409249c78a361e4414089c6983f1264010801f04310c4624c80450042007c021901a826304c420283110805049624c81e5183e04923f5c1cb0fd543ee2838e84a1ef08fc21b841521ed431e13590c6a1f3141c06e4d8f9d0a363a87bc1c7089e3e1a728c2671caa39447674f8389420ba42298f82a19b0a04866506184ea39ca220c44d20c10f6e1ed8440a1eb37e42fe50f38a1e3b3a878c26b054239da7c1c40b1f0543a6225849d0bf217dc2f8859b0afe365423084bd059a3afa744c3a51d11418620a90608bcb17941e583cd195917966c183cf1931035e11f80d6888311042f2507388ae11644804f1f854e36aa782c26b0f1938c61448e309bbb0a043e342bf8c0e0afa1fec4791bba0e121bfc3fd06fd3bd6204887a9b1f107c6c74ec79cea0dfa760c26b1d5d22ce4598d88813b02741aa4e838776141a71fc4a91ff1035e06b8e829bb309ac6ec8e3f1f6937e62878a3886230c440b48426947308fc83949bd847e1cde78d82d2878f0ec41e343fb88720fec39b84ce9377127478f909c937317e42cd8ec0936f11e427c49a7881a102451c43c7855a0f1a4c2c1c71c3120b61408f051bf11e264c289b7105a269c3c4899f87420d2c1a9810d192d264e12182ad1b2e3bba49ccef51e6d22ce6f8908a905b3b1c41689b7132626ec27d89bd13720ab424e8ebf0c16143c3c485771166062c6c9893904c636922bbc44b039609f42bb4993936e3b1c41689930f120a0487485f11b2a3a1c4de90eb130a267c1d2834321df0ed483750ed87723852875c39520e20bcc7c68fd7009a0d947ea83d4a1d3261486cc443074a1352763d0d9137a388486c89bd21d220b44cf8ec7017a0e6c6198f0307ad3b1e4cf8ec710593f1e18d8fc6a1d320b44c983b51c42267a86cc993105a0ee44c28ddb137643646c550e78486121c25e50e5839638622d6c5ad099d438e24e84e4a1c312541f650df84c6080408f8de6a1bb12a47c550db8a16135286cc3a50f11435e28782d6867b164419e50d5855a1e42037c05700dd06460c88094a053121c2aa857f1e4240a47f250d3851a364a868c3d5219f037c6e550cda1363972850ce6721413c761318d928a8704ec8668f1d0a85377e8578ddea19b433409d851b0a85433609d818b0a8609a4133874e9c4b027c71250cb880e3f92857c26b215d43261c78e9ca18f120c74e85e3215f36b42858e3d085e1342219c27d0865414e1359052a0270aac8094fdd81063f7226ec28d09b939a62428e689d4f42bc83144c18aaa15fc0fd8ea709812aa66528b9501e22aa2862c47909e142c625884009e2b014478a502f86820c9a7d9c3af07893d3e21b84151ed23e1478842ef896a0f541c2838905de030478ac04906a93c46226834508bd380e224845e8a870a6c2a18e029c3310ec70c4e03847e377e2b882d28a3709a413587e8845b40bc115413b8276146c6c9413b9bbe0acc251822d1bd6) (ReplayFast.packedGroup 6 0x3dec200870686231acc18886af0c4b12543524311842e1a5424e8311071a0e5431285e11ed21ac2312c6ab0d2a36546f986a68623007c0118364842f189435682170dd21a5409d869706221a0c7b986b51aca0e8c30d4d65887e121426785f70afe3fd43584af98476077c0fd46ef882a1c32312c6e9042e1bbc20a862515f2105434a8eb30be2365438086c68ddf1ba41ef869509c601040228047084e0d6c28286c1803a008c5818d6506423612188c1e50621189637482171ee61bbc3608e890c06142c3124e898d2a115c683c49d1f151896744862499731264248869295f33dcc38642178d2a138c37482171ee61acc1ef80410042008c0228047020a109c1ad84fd069632e46c246e98042008c57c8d070dd12be6010802315f2341e24a83f295f32be434a86af09c601040228047084e1bdc1ad834b1b0a3dcc27e4af98d2a138c02080210046011c2038fe70d5e1ba437b835b06961bec02180450a0a093411f8d148e030eb434f46959d821a5435c46a5803e008c1b546959d821c3c02280470e0236e421387150e061a540f78715008600740118045049608ec6838ad7064a347234acec10d4a1a52380cec1003e008c3808f230d291c0e02180410042008c0228047080e10547f387028e033b0438787150e2e120c010802315f242b42fb857f0e02432c7f347018e2a1c5c241870f15f242b42fc859b08761c0422086d295f31c3c38a8041003e00740118045008e0dac24a8701084e1b4c1aa8415068635741928af89ee7007c0118f5989220daa7a2c39f21b530de61b81f718ad3cae11f82370d1d3b06760800b01d93ca600f80231e4712641b54eff84d6430a760ced51d5f007c0118e8388f20daa308c3ab0c2139be14c8f748d3712cc1c4414d8d3636e43514115829a0452722c43f088a1992712c69304761c42705c04300820114023828718d92c9602b807f164a01ba352c7150622150c0f286a49c03399c2624dd58e060ecc36246bd876e0ee435e8dc9803e008c1ca83649b73123c8444dab9b56190c1d9863e9b570edc1dc86be86170c2c1724da3837a05023aac0db1c8a0b142598755015526ee1b0847e8b8f1054225843f093a171c3038d6f137617b47a24d8b882a0b2a6abc78d1aae12543c34d578f1612643b48415086e12443c7827b1f6a17dc2bf8fe49aab35546ad83311aad355619a83331aa9290e0478a4280c30c8c0304d7182761e0a2d3c4370b4d351606f8cf581360422612c0cb1c492c96794805e95731e244d182e9132d294606f8600948706d403b4a4188c237c42024a3b854a0a6c41a4a2b84b60a4a512c48b09a128663f387918a861e424ffca3713fe25da504c49f1fbd1356221839f09a927fe09088f493fb0c641ac49e9973203c455648b7888a3ed2143c283050e1852457c1c3039619e2456ceff09ad16ee2dd85bf0ba5196e2218483081a3e3c6c446598cb2196c3f788ad076a0ee445788b709663bac18649e39afa2ddc1988d70937f2dcc19a8d6c92e7360c6ba833116f1238625989e28d3f115c8714477896241e21bccc8d0662325a165c4830872112c24e837908ee0b241658f8688ef0de424184390896127475f8fff0c0e0b3c7ac43798872120c8748fb4844f0a14202416195722b3c0b0814080e7089c1bc869f00e624bc03982ef943a11dc440407385de2914248807311c10bbe1778973137d254e0938fb08d3f0de4113895305de1a7a4f1c02f00660e2a4d5c6c90d8e004a177c07308f212641ca8e1d092a0bbc05183648d3f1a7c4d589bf90ce0eb442749ab8d3e25ce1d883b913f5254e11383790d3e24be49783b70766213a497c85d077227d2478c47d1ba901ce1ca830d06ce0d8c0f28f9100e51a7e4408477143a1a7c24c81e51f2223841ca836706c601ce051807291c3220451483af14051a7e4408477143a27b44bb848b061a28a46c885fd0a1e43fa186c395061a0d9c1b2849505dd11de1da8a0286f3089c4e18995077220ba186c3950f9e372c868838700920c32177c39505ca01441858dcb1cde0d9a113c2ef105e089c4d483af1329089e177869f0d3a20bc11382991ed627044ca83b51342261c2598443020a120c775893b04f6090c84d84d085df089c47082ef06f20ebc1da847714363dac5034477858201ec12f825b096611fc24c84910fc224c44ba806d046e09e41238b4486f3238443f8f6b10ce0434397883f06a60e841a08c9685df089c47882c11016131c12d825f0e5e0a04177896f10ba0414241823f06f23b6c27784b119f621e4755813919990de6082823f1036091c5288bff06ea0de423b42ef81d6097c259847f0932206c11b872f05020b0403d825b099a23841238b4519f60ccc2838cf507a20f2c17790ea91e3089c47083b5075e0b0412d807b11e2254c49287b900da041411f892e92a703ac25990eb072a387474882ee925f0a045929035168923c649587c5021a01b41408b2491c31eac427829911c22804478895321fe15c42858e6d139d23c614c88e11402079424c8281109e0b0412d807b08fe12cc277896f212d23864278f6b13f604341d589f50966273c1d0876112a609e483f42279d2624bc4b98227076a281c3dc8f6b1436041414088f113b1089e49789731fda217443c886709560ba42298f6b0e5e21fc26382f7107e13dc27c83a512de)))) (q (q (ReplayFast.packedGroup 6 0x122c26884cf064a0ad200ec00b02c219e41a1844d1ee619fc22182ab09160104023835500ee007c00e800d0042008c022814305e619dc0ba817f03420cd457b8bcb196e335419281948343002c0b08679068611347b9867f08860aac2458041008e0d5403b801f00422ccc58781a3167606560fb84d707ee3e3a0bfcf73001619fc00e8af5064a196c33e41618342111c0b8814d05563dcc005816106861c3426382831b6617e42fe8e570a1e1c147f68299020a090c45782d082c301040058045032a0754023835500ee0aac00e81ab038a0f6c0bf816114cd06ae22381710082002c022819503aa116c023835505563dcc00f8021149e2e7c6588a4d03f207dc124904d0b9a17e423184d10e1906860ca8f730cd6068433741618016007c00e800d004229ec55a8abf03ea06940b0419587de065414c81ab0082011c1aa814d001601dc00e80231fda0bcc0ba832114d20cbc53241ab85320534005800d008a011c199833103563fb40a182f319a5065612783ef1ee61c3422182ab1dba1a7415d8041001601dc022845903b2096c0ca4459803a008c5ae832114c50fbe12782ab0082011c1aa800b00ee010c00f804507b60fbc58781f5048a2d2a1f7c24f05750f6e020804706aa002c03b802116660aee036864c849f01040238355001601dc7b98021068606841278b3300da194a127c24f0016010400f804503b2071c5cf424f8556002c020804503ea093c0ec81c719b1093e0218045049d06861a1843b0082011c1aa82ab003e008401184c70916068426884cf056a0c9465a81f717910ad600f801d004229ec0fb8ab4834700740118b65064a299a0d0c3430876116c020804706aa05340058077001a01142fc85f10b22166c231845f080e068c19c8a4905ce170c85881a102862cea0d1c3430876002c0068045034606942e18141149505361558f73029a002c34087170e1e1b4c2458439056a1bc41a286b9073e22ca15ac14d0e1e0aac15a85f70afe3dcc0a687170916053400f80231b920d9438a86e5071a1c0c25084ba856b05343878f730e2e0aac24582270c6d0aae7b9800b0042008c34986710d1a10e422781c70d1e198479584a320223e1c345840707dd0a7607e8ce484df0a6427942178282416a0c3c48d1db105d66aa8b6516ce0cbc5b1410f84ce043a0a6c17507b6061c24e84590c16143c155814d042e09bc27e9009056a19aa10bc14d030e002c020804503b205d41ed80211bf619ac2ec84cb0d1905360c3800b008201140ec81751b720f6c10b802120260a740a68dfb0cca1764265868a853b0f6c0c390130556127422c860b0a1e05d46dc829d0d1613f480482bb0cc911667d283da830f0f6c70881751b721bec0058041008a07641ed80210c0e152c22c86a11bf619b40c3868f09970a2c8044459820a0f6c0ba860b0a1e180c6d682ab0b6a1a3c27e90090cda0aee131905684df12741ed869d0d1a1164137862a82eb085c38683db038e132c10b8711057605d433782170e1a0f6c80985d90dfa1a4c24c908882eb085c3888043008a06540ba86a305121a4c127824319bd0aee10b870d07b6169437e82bb1ec11696020800b008a075410b870d07b600840118e8f07e60fbc3498481080e3c32265c4e309fd11660f08f24856b098c7134175893a098c1ed8459042e0ad40ba8f25099607740f08693183e08d416944fd80160104022828f03b206521edc00b042e3dcc33f4217842e0f6c26684e30086010402280470b8e0d6c27e86a5092a109c360861b0b4a1f1a30dc39f069635fa2e3c2170d5a007c0118365071a0f6c35286b3092a12743578f4f0d4d169620a85a4842f1a9424a85c707b6007c01183651b920e3430d85f1042e365432f461b808a011c24a84270932120400f801d00421014856861b044e03d407986570d15171e1ed80430082011402386830d4a120424c8495215a0e946e486150c3e188c313862f0766171a341c5f11b2a007c01186a5092a0d946e4838d042e197e3708df30d95085e2f88d950bee15fc1ed84e3008601040228047093a42747b4821687b73ca4346848b0d620f6c3768d910be236540058e110cf10f6e1ed8dc90db90f6e00586790d62132425386a5092a1b1c37b865f1be619ac1ed86068ac309cc2b046618906122c3474657950229ba319c2a70396391c80a4625895209ac7fc460d9c8e13aa188c44b08c10a1e2258df68497009c61242179baa1b62005c00b0d4a085c65c84951ee61bf40908499062218cc02e8043003a0084022824b1c4a2ac210bc2870d2a1a0c352849909020c44005844702ee127410b801f0046226c26885f70be215fc6ca83651b920e346cd86891be61a12143c6950d061a9424c848108f6002c7b9849d0622085c020844702ee1a540218045008e0a1c14b810909a2098470585f105320e946ca84e90d7a1832005c6251ee61a0c18882170d2a138c005800d008a011c32b84ff084e198436289ab1b161b3a330c49d0082011c1aa86c11b92198432f86d9082a1b72330c6ef0df9197e6f986030a16181c2cd83b30d4a120422b84430eba362413183a5032a070470c862a8caf12743378e4509061a9432f8dc90932115c3308657076609ec3ae4683803e008c34186fb092a0daa341c3df042e37243708eaf06221a540228047020a109c36582f10686) (q (ReplayFast.packedGroup 6 0x8cc19e855e800f01fc0034669831a076a333c4991b6d06965948c3d034a312a047c08f00a91996018816300a9198e4958343123519861a583410f5519363e2879706861e920c3c1870aaf155c6d3400d801a3b844d4400d801a26041a2897c8033006c00c801515650ea64f883b1075a0ea4423454f81a203545e842d791761934476866111421fe43a282d70532153c4778e6d0be2365487688c88cc322ec24c866511621d1432688ed05ae097c14c854f11de110c1d2866111a23b144738e0f11d519863fc87450c9a23b42a788ef074a110c416464d85ae1994458825b0c9a124c450464d8e8a09e416b82990a9e23bc47488eb0486365c75f45db89220d8a16bc8e911d6153c47782a7027608fc45885db05ae14146818ff1048d176e2a788ef027622c432684a9054e37b4301850b11da3cf47bb88a104c6375a16bc3bb0a9e23bc25482a71bda18142bf813b116219347be841b083a3a7411f860b0a1e157430184c90cc6199c7f888a1048e077c7728a530bb6033c1b881ed039e0b5a326c483090e23b47f888a08a9f153c32688db11d619a433088e68cd33fb4329c54f0c9a236c27d88ed11d6120c76b88e90ca613442f883570bf2166c27782990cd2232445d800b068622848458ef3112a0b04458464d8c9a225447481c703a619bc1dd810d189d19be3a283a11175193633288b10ff2193446882c107760a9405e810d1df119b60868c588ccb23ac11f86648cd7067c1fa81391d562cf403b808d1881199685287448a9f153c458829b11d608fc74288e711d2107c2068d531a46388446887f90eaa23ca2a7c8c90d2222543fc88eb1d0a239c474840d0a9d198627d88ed11d2120c76b8653047e1344733906a89bf126414584de84a7078413282528cbf0ec46564657873e0de2329c6531ed623b2329c2810e8919362598e931daa0a6445881e30c7223b41358ed711d619162418e728c7312cc76a849120c918de0ac81ec87f33d9c516436f8942378c2bf85dd07f20dbc25d462f8476128c25f462b81de2a72313ce05028111ce22581730542099c2394379854e12a413581e306f23fac2f88ce88c47014474b462182d205bc0ec461f88760d2c701461d888e37a2091c12306cd186e1508deb1b5e3bca138c2a71b2e3c7a0fcc27103f117be0e581c312291756057836680eb0ccc03a45cd82ca08522e4c11f08c1171e18983548b6b3c541ea4005887e00142da45b788760d0c194454f854a071c2a743e78092019a038c289025a3ec2002c5b70032006c24483e68003001400080831d6e01c2005c00b1dd5171600587de83d3002c0f445bf801637fa009c00b0025015600580548b6b12242f745818a4a16022d2c333077e03f41a885c51f85110621b84408b2712147c14583894642da260c437098114261538a3a844f122c11343fb89060fea1edc48507b502c606580b08043079401044fd84fe22da037c07f00dd135e24c8e94842b126410a44cb893239a2260c4491c5d123626390bc87cb121c1f24461890a3d6a22cd06d189d0fbe242900287b7127480043c3890a402a1bcc2a720190bae21d90668163027c058400781fa032c04f837b000e3ea2155cc81195a040459841a1850206820fcc50b1b5a07847a4842f04a5044613a9062817302e435d80b90daa1bcc1a08111074218e205cc2ab05d602e2088c02d022102e605c82ab007e0b94354803b0072042c3108fad07422a9c64b8321190d02e615580b9078607e431f868709163fcc301850b1b221aa20fcc0b907b60aac0fc83a30c3907e60fc82aa82232db401d8039006604441bc43c387de0aac05c83c30c7e1a642e4862087df0aac05c803b007200cc01684590d52042c30e83a307de32341988b2a88b3079415580b9073e110c1ed863f0762126423f849b057a3b2424186cc87df00ec01c810b192d0f6e05c82ab073e07e61d681f881730aac05c83db0da21adc1a0803b0072042c31a83a1192d0f6e00782b501d902e605c82ab05d61b3205cc2ab0076003c1e1863f0da21a1c2478dfd04c602e424383b1093a0e3471c823b03be130430243c385560bae1d6828285570aac36142bb874a362215ac28b1bf90aae32283b90507092410c424f984e0cc46154249807600e40884219806600b464c8b2d0662323a10bc3c3193107e6019802d13c507de0548e1f00ed076624c821883ab20a4411839f106506ae2c985d48347002c7e341a184f609fc39c40078a52160c038800705d5065600a807f0a1105fe06783bd03d905d60548dc082c307947c8414d809a012c212414389421134174840d017f0fe42df8336808f0c041838d58808b005c00a8a6c808711342cd8591068639ea020c57f0aba128c11d8fe50456101c82a40239a8a0f4a010c4990512085200fcc81059a319200ec0cf017d00361a583431321002e794800b080e00340108023003a3f9c357401d801a1ac400584150d65002e00686b1001600341558f730d6a26e479e400b801619cc006c00b001a19d4363844f1ee61b3c22182ab0042008c79e81c70bf2166c23084070d96403c7f386c4801b002c0b086790686010402383550556010c00f8021004601140068cb5179207d41228d04801b053400e800b02c219e41a1844d1ee619fc2218041008e0d54155800d008a050c2fc859b08be101c10b41438886) (ReplayFast.packedGroup 6 0x1ba405882810b3231b404083a506a23eec1998b54833b048c0ce42db88b61bda103c64d0cc20d143c942038f9a1f420b1c30f05e9021604282db1895048e091816309f6064e2928066824f038c6f0412382c6062c0938f9d0245049e86984911bb9048e0b184fb1d5a14944fe811309223fb40d98193033207a417b812306d60b941ce81270c4e03a4379831283d33fb485541939fda124418b81232175058e0b185068053053c366802882c7058c0c98289016e03b20c9c39b1b95058e1cc84c302c6091c101862109320e6435b8f2282c7130c0c9816303b23eb40f44163840e130c0c9839905260d742588fed04b2100c79d81630d8e1254213435d829a019a103c3990986081c1ae86b6898b0bc485842079d061b3c10384f889870e6434584c31f823d347fe820309623cec74744c38d16091c24c86ee88d3130c23484c48d171a2c3678e830df6081e515820703b11bee3458e8309f11bde6448ca7155632ac5978b9719360c7c078887c8d170e6437b8e4d0df628ac310868b03d200f46d046fb9fda05b40cc46f786ba1bdc3778a2a8def3f84858835d079e0f2c1cd80c50dee0c5c09946f79fc206646de81cd839a1bce0a786b10ea21a9c366845d0de303c454d46ef8a3204ca353c6b102a6329c0788aaa8d2f31441668c7c87ef072c34b42ff839608fc45241f18396071c44441a58d4e2fe2040cbb51a4e34cc6088d3116ae2b6c17f8006806f071c331402980521ac464d81a518b6322c59486ef010230f400b80d105fe0fdc01b415999122aac6558ca719220c940ac418f831e2e145c481f117151bbe64c8b29066a322a376c439087a41f2374c9a7147e28d2372c48b080900a60158029004a2ce2370c1652032074a359cbeb0af30c8c2bc4687863a388a2c0cda90adb0c740b4440f802e006c00a8a7885f30f2c2c04153810a054a023c40f008e35ac17c8d5c883300ac34340cd88322df40668b8885b71acc6418c8b190a325c5528c5b17c60b6c1928157019a15b236ec6ad10751ace015802718451aae4a2834512810d1e210834680c3052c0a3814e808b0184022457986f615e228bc6b3157902163558089010a2a92058c0b1081e145a290c07f0d4a018464d8c5b02b61482352c0451721147e6238c5101fe2f62189c3130d490d1e2928e3b0739046e82d811b1b85073635281cf039a147a189cdd30a3e0d1c18946d998fe117463b46a59ba61ac462586a515351b4611f886885f72cbc17d8bea8607020428f8302882f1b44439840d10dd0bee07d8c7e808f0bec023440f882e106c2078a328da71b4c67e8c1b044a333a369c6d3180a08845f846d3844608a466246d1882a3bd2367c47b06d51a8e3518b288d9b313c22e8ca68d9736c410e46c78ca60fcc7f146c5838e1faa0b4c425083e05a41f946c19896316c1678c6a8a27009c28946bd866a342a35dc853109a214440a8a0910951ae6226902c8d631ac45c846a182a6020604086a082a7147c0a946b783261ad61f682e48d0b13bc12c847e8a3f147c6458be317221a1464d451f88ba147a040c08901011ace578845d15d90c0e5c38c4917b20c0c629431380fa02141898aa48a3f147c17d8c908d4b0cfc04386a48d632e1c22e8b968d5f310c22e8c628a5b06542918f268a4337341258be28a2700ac0148bee831f30dc0f981f5187101160c78b93008a2c145be8a6d1712144c5cb418f81062c12030c33f00fe063c79b852d0a421ac43578c5f153a018459146b1994e2cbc0308aaa831f0cfc03f818f16251a760128b1a82a72e1c61d8c5302a61a9233fc67f0d3a21a220cc0d101962f6a208c0e91fd102c620e8419082228ca02bcb91154a02c402b8be2811f00b4047405580fa01fc0168054860f0c1c6c282ff1ad90c1e18382fb1aed1abe183815b04950d3e0b2816b04250d1e1a7834d068e272a355ca9b010e312a03fc6ab00fd1ab61a58345106d1aae043808314b501fe552807f16511a9e66c822319c11a966258c5317b20c1c12546a397c603f464c418f804a005c5428beb17ce2f6c7e680d1031d144e0308307004e03340ad8e488163005c5918b2916262cbc06880270162056c18385128d433c6478b8b408d3b10344a8467f8cfe10544e64467863a0e72232c4670852119234cc4390906290234bc1c7112d1a560e581c7111d188624c86211b861092349c1c711191a3e5d58acf1696015c602468d98e60b3c632468b88fa41e40f446639222198c489408181022ca2344c42508ee0152343c02516311a1617f824a8ca73f841b5405f8396194a02bc05700bd0c0e181824a8a3f2e5c1258bea831f1a0c28f4159865e145204ac18f0129053e342868702b2053c66346878d0a32ec0a98cdc8d0b05440ad815719811a0e0ad90808d031cc402e87fc8cff04141a5834513a119f6241827b048638047da42679e161da413387388cf30bf4003405f9272017a003c335000d19de33b867916020c7c579467986420c8c6b146779abe2bec1928d7e8ceb25cc199832f16d519ce09d87e28ce3062c3378749020a08fc728872e8c6708fc319466f83ca18640f4423382720ed4174823286fb114c1be431386260d6a157c2b1055e1c722b0c29b03ca0a94390445ba09240fc07a9044867b32a407a8aac8347039404d81a282e705cc2b042078932081a119c06d08b6))) (q (ReplayFast.packedGroup 6 0x63c6b34095863a05b2003c01903d6001c1198e8502660f640d9809521c205620f5c1eb06320064003823304260d520f5c23300323a140f54233800e024c0738108844319d44df897282a7054c5cc421d810602245a142138a4a025c1ec40558406416402a420b9d0a042402a8203011a2dec61a80fd1b1d08164f48ca883732fb465680fd166104ce18c809c80ff36c40ac400780fe001c00c813302d30f641cc809c8267001c00c835302d101fe1028319000e00641a983551d0a0534105869109ee3c3c6ed90c5026606e403f420b9e1e01fc104c4f704b60b0a102c0191d0a001c0f5c3d9036632f2003cfbf01ce006474281091a1a02340a68047008a00ac07880191d0a058c0f58ead000d07ae33a83230f2506e60dc85190c4107360488354837306e424882928373136c1494007860e30b457d8bcd1ada360c0038b72836f10e47ed8404836b411481f80f12081063e19a8b6c82d332a44f480b682b332bc33f8c9c82a703cc639414f83d6004a091c2b90465044e12e80ec816f081c64e40a7a0a61cec13f878e810b2cd41988cbe810330845f98221181901fe3468c5480af0d84093404795922c0c22e8afa808b2e945eb845d179900ae6bf8cf108ba3632014cc45153603d46274019805201a400c401b889211343d440198032011408980b7003608144dd8f4b09de00f40768fa10025006e0228113016e006c25881228037011400c81130052006c01584ef1ec636f4370402b816e048a00dc0450032044c05b801b0d0e107c7b1849701d9006e0b180450032063c27d839901860d7c17c821d0226006c01584ef1ec636f4023830f0521011e24c8f9e8057058c0228019031e13ec1dd80c306be0be410e811309320e341338761014e0214161802b008e080c02b4047861e06dc22d402b80aa105c0584019808a044c24c820902c60d7c1088019041e030c17c821d071a02041dd839909f6053c277815302da0fc471b802b00aa080c17d402b80fe011c0ac904305f61ba401586a3208a0e9411e86830b320d441528c7482b3105c64d8cab17d632441bd815882a705a4042c01907e2054c04286af0a3e0b3436c4153882e082a0a7c045022612640934081808a044c05b8507051603b2022c0450962044c23b800a808b0be410e81130052058c189839b09f63ab40e680451f563d3406681b4808b03346e78213037219bc6de9053029e0d3c80b80450101053e0a78152839b0c4c1cd81cd1f56087417c81cd1e9a3ab40b18f4b0822052c2618152839b044c014831309f60a540f281d90d0e1264756816305f208743428dbd0dc20732189c3131e46044a189c029068e0c541ce80e90226126475681b302c60be410e90bb0a0e379c6de85130625119e134828104fa22d2187c6c101621ba422e828117e90a46101820a84cf0d7c0538fe6831f038c2928c930b8a119c858811306be0be424c8029031e141c1a385811e961b04103867f0161082e63f80850d5e0b3462941b98426373c72686ce836b3d2c208814b02a5044e7ce8112831f0f3c7514113848e063c08983cf005213ec14b80cd071a06e40e981b51c26099c75690490e661cc486387208373044c1e7802909f60a5c06681b904ce1bb417c838d0d8231140e5845d0e961ce433e874c83730a5c70982c7038e06763138c44831f091c08984fb079e00a414b80cd1fda058c1dd82f9032e063c0e98e1304ce3ab46378c6d153e31a42bc8bdc831f044c1e782f9005213ec14b839907363fb4066820b04ce0674343814d0cca06e40c7420b819a384c16381c70546311a089c30f1d46044c17c8029068e0334105411380520c3c148825b1d5a00a41a385250226324c17c8fed0366058c7f68079037a051c0a7851302a5063e109818f03e23112313c1a10e9a09dc3bd419d833a31c2310c25b0529145e35686dd0686212220cc027083100ae015802717c1006e00d80150a2d148613482811065049e09389ba841312c46e181278412049a289c14f09871ac4353816508ba0d7655280f1192d0c3e0748fa307390c0e5c48a9d01e2317a164c72306961ca210ec3cf0219082e10386c0832f316c63b82c918d5059662786f1170d029e07180a7041626ea047c4ef0ec100a601480e31b96029404784ef02471d8407640b1955631c407a8ca6811f40ec07640298052048c6c9850680ab1cb439587270e4a164c39840298736048c02a8165018a065c24a8653005212c423b808e805312541e783cb1f5a019c27389530026012c787814d1e7213bc6d1814f0d4202c4358819d01e600a20cbc39b02460f3c02a80c502ca13ec1cc83cb02660bc4172819700ce139c24c8e711fc63c3c10e814f02c6107c181841f01621ba4140819d988a117463541659f5e0152058cc71172e03cc6534055824601540cd405799562aac64d8ca70d66324202ac39902460154258847700ae1254047cf3912a6004a02bc2f11ce101561e7812307320f2c1cd817702da02c428c849507da38a40b2808f00aa031406686a5008a31ac34781f300ad0336066819d14da03d45c942db9e0a1f920cec0f3208e2a9a066ca9f208e2e2a058c3cb079e0e641cd819d02ca023c0b1816d09f6048c05880c505ca04cc24c8e290a4102c61cc839b02ca0154047816d077604cc1728499081e011c36580c51c52144c06682db1552) (q (ReplayFast.packedGroup 6 0x15fc2638449081a087c1fd4755893e060a3a2ce07058d1cde1528db48e2f166c2dc41838892060a38ac85f1be62142388c71f04f61cca387c99706862622386c84106862142159c2b310611c1e039899b06862632382c3b913ed1c0e3fa83b30fe51bf6422834310a906ce0d986fb85421c8237bc3b9076e1e8a356c44b08ae1eaa347c2812079169611b86ac831b099434740878646021a0bfc2650319000e1ba817e8003000c000437f89560dfa043c0870b4905ce222817284e71e243a382730fb51bce150878c8a431484399826b0e411bc605480ec8a2f1bc442841d981460762114c6c520ed015e02b85168427120c10940818102088c11446f1904a04ec42a424d820a0e3c42e40e981d2324c12646ef846e08fc40e433d867a31ca328c65107420e8c421465190760e944354647991a2e3c0788aa2800b191c00286508a2f145c4334045808a001a340c68110811bb60828881027620ba375c49d1efe12fa114c22919911ba668f8bb301e22b622ccc5990dd203d40798a828dd32b8c0788bbc8dbb2ea40788acc8db32e9c56580f119ed03be5e980ef15fd18ae3158c568d9f0fdc08246cd88f20e220acc159065e0ccc5b446cb828e012c03b46c7854e12a445390dc8d83068437546b790d2259c09d89368c5718ac5c446a184f21a82359c30503d91406123850083e307c474546b1847e0412357cd3906ee305a356c23f12b91aae1dd86ab1da51a9e6308c5f077a3172352c2a31da11a861348281127d0c461d183108d330a8c169468f853608dc7a8468d8d1a27241a589f48d1b0d1477e462f871e18ba109c40d215a37c4109468b890e18ba215c42b12fd0dee1b9837b18251a1e5e28d4c8d0b2ec456a80f11a35116622c8ba28d0725341f289e68cff17bc45e467d8386235233ac25b154111b6206823f054611b2339c23f05460b4206bc48301ad19961408ef68cc30a8c22a8ebc8cb70a0486c46539e0e3bdc77388be8c4304ec45f45c59cd641aa2cccb011a7e03bc5ea458195d6353c0788bc68af3120c25d456d847e0a9c39b452d808215921b8c48303c60dc486345139a5a34a41ba8c0e885704ec4ed4371853610ac85783710ab6160a256c48720b911b6256846d20410dbe2b982d28083077c020421fa0d6087c1b741fd8baa07f2265c2371eb9057e0af9022898734ec60c83751a81010e21d8042892f103434c42eb85be0baa239c28d09c1119e012852c88b32b140788cee884f3084681822519a1105e1d289e088230dd41b98be087e3005c00a8a7480a7014c17840578d5a015a1f7c4951e710d461a88ca28783033c0698b82872f313463c435d88723b0a1a8ccad078232721a7c0a501d90d1e20a84ca847b08f443441039f9e040a192cc5d17ca089461f415382a632a218ccd710f750c5618a8318812f025c03343199d76220218ac2b30629016602c8434862b0af4417413f827e06ea12cc78f04b21f92189c4831dbd0c3e24e8f9309790be617c8882860f09e44c94217842e0c3a17dcd930a060c1c17d831318e625944718281207601c43e587c505321f041f788688627282c5178fd110d50bee183850305f60c4c63942fb935a0bec639431385f6427a183c503060d0c461d089dc860f0c1c65440a788ce029a187cc9f194a0f0464b416982d2314210bc30f042e3282183c30719590c3e1de83bf19290c1e1de8ca285f709ac13487c885f304ec419425d84ba0412148c23f04e1099e082854313850976339878a84b304ec3f4423d8f9604ec3c241cd88b2317a0c6c49d0542078485c8d9a812b08dc1384057907e0d044274045839a0114248823d0966015c0e98ed520c9015e04a8045039a08f42598057092242543678397031a43841724095839a124411e8045212a02547f6825920c908f672181cd808a38dc0228f990a0e08f412e82ab0399097612d8e21058908f602283191e85053607f8101163d020e61080831aa1049e3d887ad02761e02089c1dd0cde158412a40b781460812041c0fd01fe2d82022c045021a0d4c05b8361010632f205bc353021a01140938397047a02dc10280670226012c0a68f91084e12d414984951d9902de0868045016d08f60868cbc824f376c022c505008a41943428e9281070d7c09384b50ad9017e755805e80eb020c03a4233887611ca109c4391e2106560128194822702b4089420b88763dba0d7c44f035d082612f8ea482ff009c0bf40bf88a602fa0f5c48b1159079e224865a839b145c64e41b3853e4352023c74b02761cea022c4d90a0d007e00f8c54805700ac02280f1008d063e6378ca501e62e52058c0b11afa2bfc1908d6082d331841678c6e82931a5c63041339bda37bc18840b181622bbc18f8af681630c8c1928d5a80ff071c0e5889080bf3cd40a481e7042901561ae8b90803337142314013812201da003c019000e004c02a835f1d0a0254099816900fd015600380130132038c08440138032004c02a821300cd01567de80138162001c061836106be038c00c8e85071a15b46d88cbd0632063c1aa804b007202946e580ed0d22051c02a80a501da1a44009900509ee082402f40b19f7e0064742800701c63a8c1cc836106be0e347cf81091d0a0534023802b011a030c10580f5014a03b427b825b1a86425c20b405f816200a41fb841500bd063e18c81cc82b3) (ReplayFast.packedGroup 6 0x26ba0bdc17102ba434c0c5849110d21dc43c2829f02f61f2c24e817e82f705748698d930f8a01141bb415d8922376c6c9835b0e8605ec3e283530c9a01140e5837706ce0a2c10480a302ba372c21081a482f70d6c3a181710f2e111c3d28d9304c601a443487cb09920ee434f84570c0e180c3058dad0a1e0de43b8826d0f0a096c156824314aa0b440bd8ae886f30d6c6c9828b04790d6e6ed850502e2376c6c9810d00d21244198828b04121b441238e93060625bc6e59043009201e2198c10d09220ddc8328ead0a4a1f7c03c81b482e3219c394817110d60a0421c88690a0e08fc2418fb506b617dc436857f1d0a41ac432417182e21fdc869833110da1ca4414853110d619441bc45319c860cc6414833110d612448328829066221ac433842d800e0dde2488624866321a426683710a0e388442b417190ce05c44148f7910d105c60b8833086b721ac4338729202a180c28586511d310cc6436886910ce1ca413e863282e3219c198886b02e22024160904f10d23fb440c84ad10c905c6394827d10ce10f40e5835b05320ddc43284b102e221a42ba867286ef219c216886886b7219c7f6886508da21a2198c867039605dc266832f03a6141c10e432f8a0e1a42190c47906c50b8601c803f06b602e210ecc55021a08745fe80a918a9034e0698390815302a4748421d98aa0cbc6758fd3168633c410e8ba50196027c1708330843b0874673832f06be0f4a170c0f11e623f3210eccf3065e33ac190830107763f4c5a1821d01fa0ccc170432186420cc67de8ac8865f33cc1e68ced06ea33c46a28ba51f7a2b24078853101fa398c5a1424f849e2d3c68983311a1d093e1278b49065e2d2a127c3330d7907161bb8c06835f093c58e417182e207140d7470582722032381c00707ad1026206840913651bf60178e5e8d5b02ac063465d8922425215fc33b0b220afa310d0f30c150bfe21d85b884cb072c13288c305fe188445584b30cba0634005889c8c43072c13288c305fe071c7f7888c85ff072c17f88ab117e08fc852873c85ff072c0e3888d04ca230c0e082c1037a1fc434980bd054a25bc7e98bde84cb072c31081cb04ca1cf44608281054e183445f426583961cf4424860b0a1e0994302857f117e0f0c15a82d684cb22743f88279046e3b3a0fec24305fd05fe0bf838d03c209947c08555090e090c0fe46938f2a19fe33f89df09a227744ed849d13b220e42bb82ad11723afc305850f1e12062c4a1467f89a227747b5831089a313444ec4665854a0102268c7950cca20e414084050bfa143c26846658906276a306c483093a428a26fc49d068f0d1c75f44d19472276a214c2bd0952122c13d84df09a210a46f590fd0c15137e15e8efa88570ebc47e431193b6275c3ca860d13be10ac41c83b1055a3a04301860b0a16143c784894309be277418886648c1b275c4ec8353000e0b1e0868216855f1d4c157871d0c1a1d6c16382c3021a1d5c1d78c7c8c8f4314312c34f06cd18363238f8907760b1c3a98f6d0c1a126431290650ecd191e7b886ae8c1b0c343ad4037806e237c33f83411196070c48e4435854610d22bec3a30b510e6e22284d086d71c0c1db83b91189095e24884db00ab3c7402a41b389521efc25087e680ab015427d83cf079612441ca838d1b2606cc869828b1d9a126c12b839b06d61ee4393879507720d0c64c439b8d5a1eac39287ad0e7e1db437b82ad0c190dae6f983b30c0a15fc64c836b068604146cd877686d71dac6cd879c84af1efc3f187a10f621cd41a183b5193106ce24880ed1e72286424d81b30d5a37ac30286030afe36b4323839b0afa1eec3c18d9b04ae0daa1cdc7ad0f02366c12b839a8c8f04143c58d9b04ae1ddc0c587488afb0ecc0d98e8d1a921a4a1cdc76d03161cfa1b5c76f03161d0202ac4fb079e0f2c248839907360e5438287df018a42ec24887df06d615f41c6888f00aa1bf443e86470316434c07683ef09361fcc6cd85e31b5a258c38347f3a106257a323c6fd00d2191c0da832f1c6e280c46681cb02c91c1624887df06d61fcc27d83cf072a0e3444782ad0e0a0edc49783b91d7e12742bb8605118a15fc0c58d9b129d1fce27d83cf07960e54444892f0fe60ecc3ef8839068601523f9c395111224bc428838d089620dc44a88150316199c3f98233104922562438243054e1baa02ac0551f5e01a4033818b21a63e9c1628750911313ec1e78889111f0d7c5548faf00d2019c0c590d31f4e0b140a448899eb21f7e7ce80a50cce03b23b2cdcb155110d615384348a63033c04f853086ef0ddc1ba8d0e887f110c21f89e4856f126480342b385660adc15e8830886b0a6c487417b82f610d23b1c4a31dc51a4e3ef877e8c43188445545ef8bde1a4c33f460d8486072c30647598772010a357c7650ec61d641b887528a271cc41b8872686f7144c1bd86ae843f1e2410f88308e0b0edc382487d94420ed4502484d802606e2425c439217d212680a88bc907709d4753482d85023bdc74c81048ff304e462047eb8872110c3cd47df82761e7237ec6fd11010dfe23a837e8fa32d1c59b8225162d1f3622b8f8a8c6f1114221873c897b12f431b84be8f8f0a04819475d8276261a3aacf131c6508c6250823f017a3b1c1184583854a160a2e2c0bd12de2fa21fdc5c50ea9087e24190ad0bee))))) (q (q (q (ReplayFast.packedGroup 6 0xdc439940ad838e0872050c0a11c421c9a050c72f06da001c06e817100b343141eb802306cd00be3978f6b02e21cc4017838f0e4e1974259838d0712028c70b402f805e12c402c872c805f12440b88731005e11fc0ee80590e5a3fb414c818b0e3e0d6c050840720b604dc251818c814301643968fed05321cc438f835b08d217a42f1859b1b5a0b2439184650876071c22f82af08623b54129872080b305c4398840d00b217a42cd861f0e45016611f8468805f1cc438d802f00673de4390402f8e620944017871f093219bc8278dc3055e11b4396402f839610f4398827707ca1cac24790290b9e15943924005800a05c4017803300b100be0b88eb30bfa143c352400582e20014017803387461c8a017c00504f605c401985f70afe1a2c7f28d9d071a101c41c802f107a103441f402f847612d48598137005d016611d81ef048e141c68f400f801e02b201fc00f0345002e007800a807b003c092403b801e3eda018c00f0b7d00260078dd0800b05c475985f70afe1a2c1c78005001200ec42c400982e23acc2fb857f1fca1a2c1c7841510b900160b8839f03be08ec221803d04f607ac0578eb30bee155424381fb000a15fc345838d1fca17e42c484c703de00fc35d832b205e0b7c1f083690c9221bc23c83dd0bba114c72b803101420b740be8059022e0454004403f82e23acc2fb857f1fca101c11d839f096a00c409b90b2807b05c401dc4951d6600e62fb827b205100c6018838d0d16178c285803384f63bda018c27b005f121c0ef84a309a617dc2ae9091045d00b611f87ba801f00fc01d800f005e06240168031016213ec1ce824902e211dc01e863e806300bc05c802f007600e408483d504ae00b60168033005e003c31f8655006205620c4c49705c102c6017800f006600b4110863e8063003c01883a50c7900be01c803f06a9003e019802f001e0e1c01d8039007e02c40858359031215bc0da82450dad06d61da83ab0d85062601c803f01620d6401d810b006600bc007838708ed02c60078039007e0d540dd83d4801f06ec007802f005a03b41288039006600fc1aa80b111c2001c36f86c900e60622058c03f00720d542ea821900ce06d41af87df092e170c6d580b0836b00c4017802d0072019c0da45d5807600fc2ea4219807600fc10c85d5873a0b8647082e0843300c42ea8039007e125c33f83550d520ed410c45d5807600e4019802d02160f3c1e682210d51170e016803300621c6436a83a502b115be6d586d5076a1b9a2b3c9bb1b9d11de019802f191e2fa465082191c9d0cd61c783a71941091601782450c221afa00cc44b003105fe248817e857301b415c87d0850711bc6cf424588ee00cc122864b11c2190c1d382e91ad20d0431e4245875e0a0a01ec03b007200f401f8689074e0cd42b3824511c21b8a2b3c8e10dbd09161a2840d04890cd623b88e10db50916019802d1ad60cd45b84031848a00c46c98634848b09140078dc0848b091400780ec848b183c01d8039005a00bc01e803f0212159c30a8245046e410a2b3c0311fe218d2018c0310c1e00e401d8109099a00b401784ff0371125e1ca86fc837700ec01c8108806318b431884770c5200c423682ae806318c423b8629089200c401681bb037e0704160849704d618622b2c44d21810e167aa836706ca0e1424a830a829f35a40b18d78815b02b40a780ec82b305644f142db839a05241df8750835701b40d5426985b60a0413489c48a9308fc11b80548387070c3a4453d8cfa2492298c1c7055d14b60f1826b08721912288c6cf034913062f98585098113263378eda845b3cf402085f6831b08b4345411b823627140c680548237132449f89c11332262c25184e5080e105420689b50f1212542588f390235132626481e3206e14b42588fed053209542b385650b361574288897512ae252c21d85b909463ae2296c18d12ea255c4a589710876418c20687170acd14460f08fed053214b412a44e58876439c7c285b889933bfc237c4470d421e3a223c6a104f609ac3b441ab930a06ac226834306750afe1dc845700da0afa0d4c44308ae131c1cf83ad1b2217e42f885fb0b1216446ca850d06562e3470a8dbb09ca2c940d4846f0b85015616a897900aa376a16ac2d50a2224f440e8779053e25ec49683b912a90b56288893d0ef209ac16a853d0ad617f44164379821a3b2a16ac51120c624f202ac779103a15244bd83790ade17c422389791b26098c264853100aa041415682d50396229486983768a931de429e84c9899221a408686ab06a6325a29ec5311ed6386c4bc45319c1221a2264c4c912910de66fa83788993255440e8105061a0d0c877895c888f1de470d8ee912910de66ca8e39103906be1c386cd216a0d8a0c4c0bd035d06164408801039620844428243030a04342828c551c5631920c2c8810e6a2004422805d1042121c1bc8877091e072c21e827904ae061408f8de7080e111c0c48431203d111e8148548830b1cd402e84870486072c13c81850a9215542ea820086f320841f2888486b71cc4121871e86630a9414d882e84db09a4831853d0e6d06960e9821c832708fc3af417b9d223c0c25980aa82bb05c4248815d0316364c869826302f60ddc076838d1e72069419890650325069624d88690d6e090c6cd857f0aca15cc4b182d3055a) (q (ReplayFast.packedGroup 6 0x72c24e8233054e04ca119c63304c60ad420a8dfd04650ad60e5817709c613fc10e8421047e417c6868c6484670ad43c382330f310ad63338ffb0ee508c627d8a190cce1f9c3be824309221f8c869874f0462072c13b87d5205215cc16882a5005d0a1e2248f8685070dc443442618f720a1c18c87830f7a09ac1308282850f0a1c18c8f6b0f7d0a1e3d987a306a608ea141c4390b9617c479e8e5d0ede1ed414187410a32101c34985b90f450a0e2e5869321ca1e8a130c3571caa1d043dd822b8f7a1efc24182830bee15742bf82610f0600b47be81e30536128c8358407045641543db42618f7a0a0c2fb857f090600b41e1906b0f6a1edc03884b10ede132c15782610e890a0e21c8f3d1f6a1dbc131826b0f0619bc038908f0f6a404415742618a0e0a0c3de82610e821eec27d82c1209e13cc3b784ad0f6d0a0e13087410f76120c017802d20e909863dd90d30f7a092612487bf03661dbc13d8253854e1832124c483058240ec3b78f3d048617dc2bf906b0f6e199401741b3849201c43da843720760a6414481e509c61eec0d98346849309243de8783054209ac30687ba84931e0c0c5874104661a4a122c39f069616ac1e4423b8f720d1401783af0776184a0a7c395096a053c1b142318fc61f9c1f2874e83f71ab475680a31ea903be0778d3c829f0c2c20040a1814218e40a7842d00e5053e0fd8639016200341a9814f045f12c410f414f8f12053c08289a3132e2ae42dd8d69080e10247f08da8829f1e240a789a1047e103468987551b01053e3c4838f1af2053c00382e91329087e248800e843313243b441fb816207ec0ae89ac83f71334050c0b10a0e02820f5c16302e102c605081a303d602c408289a30f1a0e9441889970e1e43ba0f5c0a1034613ec4e289a5014213ec05889c1106626641a183b502861e2425880430abe167c0eec2a5017a160c23a82308163068c0ee81eb0f161e046ab80b10f1212c400741eb83ba120c15d85f70afe0e940b18f7d105e105410f882b09620fbc07641dd8f06058c41341d7845a17dc85487888143077405081d71bb608fc41980bd06da07ac781903503f6302a0f5c833017a0db40f589ad07ae3ab405e8be903f70ed44cc41eb86da0e3c6518ead17d9028605081dd83ae265c1b68831017a0ed44b78c3281430284412878102c7120c0ee40a183ae02841b684f109621e241748d7505ea058c7ab8f130bbd02860eb83b51d0a1e2417481d706da028417b83a51ae50636241838f0319077687a82ba83af38840eb8ddb1349075e71089a30906075c15d878283af388441389a30bfa143c51c878283770d4c2838d8283470e541c280a30d3506361d383c48313068c4828803031a240c1d5890b071e3a840d189051006063448183ab1d4606240748c60834724240d1890b031a240c25082af100606ec48783b71d0215dc301888b0a16062c48b890c8377200c0dd8f6b121906ee157890b09060a0487a84048347242c0d1890f1ed6243423788f9031a240c250890111fe367c2fb857f21ce101c48480b1082a1e2448384c5092a0b8c1f541a391fe242c47c8243090e063448184a1120241cc1d9869f061e181430185550afe142c6cd838d03460a0c48641a3880e242c47c8243090e12440eb8909015e105448390df09c106360c6890d0346243c0dac4910966003a0d1c1b51202242c48484e3031a24340d1890b12121e24206859b12161274143888b031623e427288fe836b12d40da86071202242447f8759100506d6480890b093a288c40141a38c0e10d475f418d91fe0634482890b12121334759839f069617c40f38d950f12240438090fb121d063648581a309c624241658407082a241c0c684350c19068e484890b0906243c0c4839520e20b9c1fd878905863fb20c6c4cd08de09fc28c888a831308fc485417f839606920bec13b102105663bc861b0f1904de0799048824b095c0eb411798ae0114353411592de1842089c27b1dda396c6cf40b9a0761c22058c4390906151417485bd1bc60fec28585cf080a0b3c81c4033860a0c246b5402f81621ccc01985f11b2a00bc39a872508ae341c39840b18e5e00bc39a80b10e3e02e47fd871a81731cc46c9802f0e6a1274058871f051a1c8437d817e816302c40c5871a81631c8c05c802f0e6a1cbc0e582330e420a2c15a87310e5e00bc39a872b01623d82087cd95202902e601787350ce219bc225810e81630a641304033817202c401940b98e46110c266871f0e222892058c723099a02c42908d9f0e6102c624c802f0e6a01c481d81e50e560a64392847f08ae126c6f586050afe1cc41e1872e80671c6c13f80b10735003e007847e805f00cc017873304fe1c4429081130e3502c62418730806702c438d872f0e6200cc017873301621c6c222872f03961cc47da85f90b3640e439684b10bfa143c3398ed5055d02c60178733016202e4089c1e5051201c4847872b055e1cbc808873081731cc401787330e3e122c08981df0171044e0178733080a1cba05cc71f048600bc399848b0bee15542bf81fb023e1cbc7be8407082a438439540b18e4202c4398802f0e661c7c245872101720a6c2518371218e42bc393838d0ab60e2405d8ee2817300bc39984b30a2502c63918731093200bc3998d9f0be20d5c05887270966044c23f40b1805e) (ReplayFast.packedGroup 6 0x49e1ff8fd681630a7459f40ab9a0203f45a3406b9c4205742834047838e27ea022c15d144d00e602180450072126400d9064808b1ecc00d8785050608ca021c01b047900e600d815d21321dc43c287c5046605c437285f106ae0a7c779401b8f8a057411988690906141c11f80390e86006c3b884cb1e7a0b8415785f70f9615fc160906b09e61f0a01cc23f0466120c3e282b520ba3dd43e5826f0f85006e00d82af10d208fc3e2903b00e20a6416087c107b61f2a00dc8690f8a08cc0cf9011003601c43e0401b8f8a1d0c0ae850702fd0066022804300361134093843b00321fa43f2849d056a40543a686070c0a166c2aa855d0882117c23187d3080e107420d81cf21c2146408f877b206e121c0ef82a71dca092c0ff40198072006c226801900d6011c16a848b035221a418687bb09da00ba023c039003201ac3a580b10036049c24c80ab207601c43b08299093600bc70a80470c0e1824434859b0a82212c2038203029e1cdc3dd40ab807200643c680450de609a41fc406b856a00e2023c44d075a3d4c12240198072006402380ab0c06142c0d08d9e808f006401c801b089a049c0358047027e04cc3a3413f893a10ec20690bf0b9636543e64047893207bc25a8ec502c208642b08173008d01ae00c8039008a010c00d844d024e10ec05586070c0616442cd850b1096118c6cf840d038201a40a1806b1ae2011c1d9818102f2291c246406b805e0afc1dc82af067601ac09f8030828712dc3b082728157006c058869e803300e400d8127003202ac0d98fd1005d02ae24c848302ee06a4055869f0c0e166c220884b080e1464101814f0f81006601c801b089a10ec00c80b11add00661318039093a006c2268127087602c434f80190c0e07042c4859b08820b843b984950416016c0cd403980861f9c241801b089a049c21d8039203a16e201cc7e709063f643a78407082a1f5424a85190efa00e479e412387720ed43df40b1803602ae1dc802e8087011402190fb024601140218127003602ac87c8868815712cc05587c301620b9c17640ab896610ec0a1838d0306103424f80b10b720b9c2e7838b0afe12ec2409095015623c20c1c7db09063ecc0174143889a41c417380b10fb63acc2fc8591066e0ebc01740b1893e02c2091c04306a6011400d8127000e048c87d814304761eca0a1c143074e0ed43944143828635e41c787c28247010c022801b024e1eec43483a7037502fe09180bd076a0ba41bf4043808a006c0938043017e1f9424f80b105ce0ba43de839520e102fe01781270036011402183f5030602fc87587ba817f0fd422683b509560ba405f8337080e080c2c7858d054a02f42ae85cb1dca187416a85190e95060e271844d0876103424f8483016216e417382e90b9e15fc2bc838d1fb241c41158740816310ec20681830b0a16e2021c44d008602c43ec87db09063f643a3802f03560abc7f782c1049240ec0898774835706ac1da90eb0f6d02c62588fed1daa0a64157802f00da11340e389850b9615342c681ad1cea0ce2021c0b1045a12c40d1802f04c20ed4021855f0b3e17e412a826b045d09560ee87e4845f1014240800e845b1f643ed8209853614b20f0c3d307ae3c5467a4045808a364a0cbc2b50e950116248819706a6078402284cd058e08ca0f0c50509b5065e131819703c23dac3f341e1856a40543a58603031611cc6d680550f1a07841508254832f065c09d8208832f006c0cb82098462136a0cbc263056a405430386050b3611040cb82090e760a2c81487388413062c23990290ed1065e3c3847305ad006e3d6801b0f620b2400d82090f5e1ec40c582dd0ed9006e10487af024e10ec116801b007a1db4123819705320b04157908b08da173c02087a8832f0a3427184dd04620d4c0868196803708fc00d81270e7e18740e585d70a1e421c017422d84121ebc7b5802f0f0208243d7829f024e0d4c0868c9d043f31dc277821e803708243d7844b0f6208bc00d420988761eb424182090f6208b4218844f00360abc2588ed5005e1e0413585fe845b1eb41688415045a1e9a168c1270f5a120c21d901d08bd08b609387ad09063f6439f843b04121ec4203840d0a321ea43b68fed053208b2104c4830896127416582b5202a0b8487884150e7e181c3b687810f4e0a247184127861e0c2c1a181270f620b443d68d9f1e7a13f4135876d0e7e1e0424c820920750c2e1a181270f620b44103843b0bf217dc2fe859b0afe143c18587a3061e1eb42418319055e3df411f837108ba0b6405882631c250c66834900f1bb21ea43d387811fda1254104430f86860c2c103833f024e1ec400383d286170d0c093830b072a081a185c2070f620cfc34d80a907a9049e185849905a20d0c09387a3040e0e541b380a3035d0c2e1a182d10eda0b860878f3c85a30d0c3d6834305a21eba16ec49d056a405439f86050aaa15fc8738407082a1e9c24783ed023e11c4239878085a30d0c1038f6b0f62124409280af05a21db424382b5202a090c39f860508e613842aa878104c6392a168c7b103160b26099873e824f129c1a1810f202a181c30285ed0afe3cf43b682b50e7e138c3d6849907c6049c03887a6821f043c2f842bb8c12150439b42b5856a04cc3d642b58266072c0178e870c0e166c70c879c846705743e44133887a))) (q (ReplayFast.packedGroup 6 0x672037c25b0582028c0648e651e8e17d426b83d51de2152404b819b00dd032612d82c1013e018c82184d70a91028e12f825b058226ec05183d5012e027c0cd809d9e82027204fc1d302f22c82047c0c901a2411422d808f012e027c0c740d1814617d41f381428193022c0098143013f26ec1ea408f811e0f5404b81430146116a047cf47137604dc8254089879e023c8158075a19e3a7a037c1790c4e335a033c1e50512159c0d5819b012e0f52031c2c1048e3c3c1f4828900ce066a01fc21502de0ada01dc16b0b9900ae14a8034804f1d341cf873c804b1f1c017401d9bca005e1d2802e802b005407280d91516037c5358049009e07cc0fa8a8d0cd22a1a00ac0d90192037c53580e515162a240738a93002a2a44182808900a204341dd8157002e00740f6836d032a2a5a00ec0251fa6296200ac0d9021a0f4454c4001a19e0494867800120563f2c01d803f1a1a1ba400a8a2b043a0b342c04015838600d2000d0cf004e00740158109013602348158fcb007600fc000801514f62b3c53380f3039e3a341058ae4802b03d40788bb5161e2eac746820b177d0006013801d021a0f3c0158109011a01f48158fcb007600fc686806f0666000407a80f1064600545d686d91fba3a342ca86dd0a4604047e14015877600545db8ba11d1a0b345e04015802a0ccc01280d5060a3f742bd859702ae05440aa851d173a2e6c0318177025d00060138d0d007e40ac7e5803b021201f4046802b003a01bc08683cf00ea29cc53e80d514e2055c01283bb00020db4359840f013e040453b8e8d07e2070c6fe82e4813f193c121863a80030c141998025018a29ac07e83750002190429740759a1a00fc8158fcb00760424046802b003a009c037810d079e0eec079809f0db22aec5688e8d060a1b740d3810100ea149c2d180d306da0dd40628a8a813f34348158fcb007604341e7809f02b6055c0a88155156e2b1c557811906c9027e08680d1003a03cc00b80271a1a00fc8158fcb0076042403e808d005601bc01283cf0776027c06280ef060a07b4001819586e60bc454740ef821a0f3c0ff8a92813f00941dd836d0d662b745608e8d059a2b9a037c06f14be295c52e80f314c23a341668a6280df03d40788b0b16122c1c74682cd1619009e00e810d079e00ac084809b011a01f48158fcb007600fc68690cf00de009c53480f1162101be5e580f115ed009e012868508b2055c2a783bb004e29fc57e801701e60c140d781ed1d1a0db434380c504462a5a013c68508b203d40d78e8d03750076015810920563f2c01d803f1a1a007468d90cf021a41bc1e78d87060a035457f8cef02ae02345bb81950a4603bc7468687034e01bc07d80a91861007608683cf0212026c046807d007e343410c90cf003a02a4013401d9a1a00fc815810d1f9600ec084807d011a026c1e78219219e0074054836d013e06b43778baf1a222b4c66d85b30a6a14a45a68333034e3c9a0d6cc0917f62a5458d8c29185e06b40ab81a7038900760628027003a027e08080ff163500763778baf1a222d345698d1718120ccc7e1809f06ea14cc00e4027804e2f0c60e8d4b19fe2d7c6a383c119c6005c04f80fd06ea0c140ab852e843300ac08683cf2056433c74684ff1bfa0b941b2420b82021bba015c10d0056433c101c3cf20563a7a0ffc0fd0ddd00ae867902b0212026c6868fcb1d0a109401d802b007e1ac4374403396ea093c06a80330725073e56d80f117690716182833308cd070e0cd86c083770b3434341af81de2eec0788ae0835b03540688bce83573ef40cd41a98406185c08240ab81563002013c0270d3906863bb80190ed5060e3cf80190fc105fe78a8dca824b04940864179855e14c40e1414f8932136a03fc07f0a79052e7b5811a817702ec0e241438cea0332093c48715f1042e266844680670bf401940cb887210fa040c081084d02d61ca81ae816702343eb403f9f4e042201acc73007e02cc01a81791a76053c60c810b177a027c0658d410986425c00e85370b0e34fc1de83908167139c01f803502f234ec085814f18322ef404f84c30286043201fc03f02f234ec6a083bd1a7d00fe0bc814f098602cc0bc8d3b029e30640858bbd013e032c01f812702fe052c1c885a10a5602d40f78f9718e505fe059803f02f234ec0a78c1902162ef40658017004e07b2093c0b3007e05e469d814f1832042c5de80cb002e009c0f68cfb02f234ec0a78c1902162ef406583910b4214ac11c84b8807f05e469d810b060a0c2417e8d351a8634bc0a9803f19f6053c60c8225024e3332059c17f02f234ec0a78c1902162ef404f80b3060a0c2417e8d351a8634bc0938ccd044a33ec01f8c7282ff05e40a784c282f331cc0a78179005e039c0858dbf0b31042e639810b1a6a037c300817382fe31cc0858d3502e6053c1e68fb9098634fc0c0c02f10c20e94268417f98e6053c0bccfd3212d042e69f8c73067e05cc06f814f1a820efc0bc84c307a6215c085808d212d05e66398fbd15c6350469f814f18320d7c6928301010e3f4c5ad417398e605e40b990cf09320d8a0b9c39518e605cc7e28b5a82e734fc0bc8d25072a05fc69a831f18e6433c6a0836d066614540b98d2e82ff2944639417986be053c0d741738702002a0a7c0a918e5050e5de83bb0b3202ca09fc4b31c39) (q (ReplayFast.packedGroup 6 0x98c037825108e6024404b82a7013e0b5a048c8a30e9202443fd409f9ec207f41ed4097812e08fc80a86050c1640a42878ecf0fd9025e45187fb0d62022681485731d9d01be014808900de098c3588096812301cc183406f8122199c037408b84fa3b3a037cdfd011212741dd8247054e0274045841f013e090c13b8cf903be028c37c86f510e228c42288e0d08263ccc03786c70c0a072406780bd0afe12f2051c1df04ee090c0c382df04ae176a04fc96912da08fc252409d890a121c4b4408b811200a404e809f04ee1764045409f82ee127447d81f1047e3e9486b860a813b37f4048817709c211e423d813500610246044802902ee08fc153809107be12943c4809d013e091c49d8eb104ee04840c38cb305be04c423c825706c5027e249809d8052022411f8263012f01cc1384091805202244d8848f1bfa098c04b893b2052181404840978052022411f89b11bfa123c1538177001209743ae805d012e083c16280691599025e12b8366812301cc78f4089811218ca047c0291275022e47d824310160ab46cb80731ddd022613e8132810b13fc0048506802f01f403f8017108a120c21c84cf0bee15fc2fc858907863a7443b838d092a21541758362802f005c422407f80fa00bc140825280fb01944348841133e00ba032c07d00ca220c420843b04ae124486983630ffa1a04428870d05be43942c5832880fb0194441807984ae0dda032c07900ca41ea03cc07900aa0194442814f110600bc03e810f1d3101f61d2884080f3376c441802f03de0c3411385f11b2a019438a888480cb0194027c03303c1004606280c7009e00440a0840280ef019c381402b814e00aa03accad01fe2fb2033c067016901be153823f0dd5019e0548f470b6a17d2031c0a91e8e0f5a030c07f043900a62a1800989f600240148061020a0cc411f8063090609ac6ef4063a14a1f82030c0090066018401480650412018a032c4fb001200a4032826b00ce120420285f106ae418c0144067801200cc312406580661f948528061206d018e00484fb023500a600484fb005204144e288310066440402a806189321892014c00900c220bc1988073130e068c05089a112de00a2030c03300c21264004862480c3002427d80610906121c49f4061801213ec0a5810b00c2101415285f900c6166c49a8933130a0142031c23f03ae3cf2030c8331022208c265805181420622024c49920c900ce1ca800680530b0c2d84009806600a400480490d623a4c4db800707aa05fc1b34049801240ec7f68049006600a411a825109f63a4c17b805100c2074c0318007039a05241cb806508220602032c1d3164201fc1da869480c701cc34b40618066014400480311d2640ec01481bf037a04f481183d5000e1ac2028c009005208d4128807880930024033403381520024014902b009240ec68c8fd3037a00cc028823f0546041442883f701622fda019c00900520f441e782031faa01f411a8fed2056012481d8d191fa63f2c0de814705e6109403083bb006608d436982b9045208fc042870510f500ce1c38419046a08fc33d880d124e0ed40194051847e247a024c3cf00e900a60148051093205ec004903b079e0f4468c80491fa606f2024cf011fda40ac7e582f31d36051c1c3824f009201bc48c4051805202a4014824700120f3c1e884fb1fa63fb481582f3070e01bc12789f9108e253c88089f480930bcc1c3806f049e27cc6618846805300a4024806500c601dc0048fed09f61f3c7ce8dcb027e014402782f5084a01bc42d885f030221742068d1c80ef1f3c82140638012019402480632086019e749896e80c700247f68065009200a427d8067033e06f476a8e1300c611e40c88297062e0c0c0bb81a915ae2c945a8406780120194024802909f600bc347830318ae06440e68c4318b2203c59183a5034e2012032c07b00123fb40318ed5005201941ea809100cd01be05d8c0718160dcc60140678b8e0c82032ce1304c63b5424d84791fde13ec1c680071f3a04141cc806512ea120c25f85e30a16367c4a340658d16178c2a98127023e438485d406380c605b46cc842480c70c7418d83d48093091c014c009207601bc024802900ee019a014c009207608a40e9802f00c600a4107816480c73c3c032404984a20024037804903ca01e47f6903b1d2600c417b811d00c60f540af8c43037a08a203cce931c6e398c0a483d5000e01ca037c00904a201bc03b8e931cc60f54003807318c101de787807880df01240f2800909f601bc73281d880df40ec822904300ce074c28f8899013e0e942f74067a0be06f2024c00900ce40ec0e98dd7041a08440378049060605e4621404989ce019482180490be901be0e982291885019e004903b204a04a40958fed03d2051437040638796001c127884e80a70414405887f01ae1fea009c485094643da004c4ef09f6022412d8013005e002402982470dde1a3c62b405384be096c16080630ace019c04e83d480130a6404484fb09de004c01780d10582097c12d825103a6009403780771e1e3c4c0328143005226ec00486c5027e014c1bd885c80ef13ec01281d3005e159c0b48bdd042a0f5479a8097064a00a41ba813f00fd01be0e982470dde05a466b86c500e5004e12f825b05820a64047806f0116179c03b801303363c3c1ea81790ace) (ReplayFast.packedGroup 6 0x261c21c844b008200a473b4041801a0a9c4c640338272115405f400d801a261a014c2850efd003600680090066191a006c041001a01444be8029009b02147104041810e051441280f7104600a474984b30532002c03e88111d66084c020400d810e0134006897c810f26440358028801b0d4c006804d010e263c00383ab1af20e3c4cb408782560e7c74984b30532002c4cb89351d66079c020c5f700821e22026c19f00f60d4c006806d075e2dba014c353001a00a44ce8693104e0284028806d075e01ec5b74029800e0d4c006804d005201441d38989071e35e2026c353001a013403e80f7104606340b8404d833e01ec1da806d16dd012e7ea804b079e1492025cfd5009a0d7c04680990126026c02580df0cee038413180c306be087404382cd05e2088406389d1139e183400389d4810f347c68a8d211a12303456c8b530602021a06fcfd5009a037c1ce809301360d7c04c867702e605ec10e819b04c905ee3cd8281018905be087879b0f7206343d5413f827e06920b6c0fd164d0476050898680a70ad408e40038006014a013c003004d05ae001862682d3000c7304025800600920b2c00303050016001800482bf000c77f415d800609620adc003065d056600186ae82af000c328415580061b020a8c0030d41053e00182f88297000c4714149800628aa0a2c00303a9050e00189c68283000c28d413f80062262042c003010904f60018506826b000c281413380060a52098c00310c104be00189288257000c4cc41278006214a092c0030fc9048e0018a1e8243000c441411d80061d3208dc0030f79046600187da822f000c3d7410f80061f82085c003110d042600187e88207000c50540f7800620ca077c00310fd03a60018a1681cb000c50d40e38006280206bc003126103560018a4481a7000c4e040cf800628f2064c003103d031e00189d2818b000c4f540bb8006210a05ac003131502be00188d8814f000c3ff40a3800621d204fc0031421025600187d28113000c14940798006029a03bc1230dee1ec2030c009206201da02ec003052d015e08184ea8057000c015403783a60182014c0511301003e04b8104800700a404f803700ae000c1d583af129e01e44fb40038006043401b805d18fa02240d080790f5a12440078d931bb6126c277825b0fce115c0ac40898006043404f8d9300ba31f402b8ca504b60e840448e8c806f126402b8003021a025401b906500060254086815d09320d4c6c9828f042e324c29280e91bb6003c0ed84ef05b500de24c800303ca413c01e909503a601ec4b78353164200dc35140958cce0b14001810d00ba000c7974057814602540a78003021a01741a98057043d028e001810d014602540b8881500aa206c0da8817000e0cd2051c079012102566c9800302e202bc051828b04c600bc05a83a1106e204c1d68094816b000c086805d04b631ea057c0a30516208403c8884814702bc05180b18a862212057c003021a05c402e8517075a0b1463e40a384c6000c0b88835104a0eb405187ef051e025440840a380ba209422b800302e20eb427586070b1200bc7168822812301f4082405d9b26124414c80a30516136c001815d021a09441a98505042e3a4c003810500e6024402e81a081470a6400185091d260d4c086809f042e001c198409f8006057204ec569017a0eac7af40798006057402ec05d00f202740018353040e006430983af0f25027604e8029836a00a204ec07900ba1ee46ce85e10ab23bb203cc05d005d005624f801480bb07bc12380290006017413c8243021a01e41d08117107d01e61218c5e80bb01e4001805c80f3000c08681ef00520e8403c80890123434c001806906a61d9455480e3042d0226001810d0922022483285c480f30e84001810d00520eac03c80898922000c832831080f3364c0f7824704a2098c1218003022e01ca032c50518c9017608681ef0486091c62f40299c86000e0018dda802b1034143400380f200a46c9828b051a136413180150012000c02e88a9048602240c2405d805208c46c9828b00120194001825709b20054048894d00ba0d8c4ac82df21ca162c2db409183961364131824305b240a42b940658006095c01482311b260a2c14684d904c6005400488f512ee27b402e836706c60c3405782e3143a128407b8487048614e42aa857f0402439c08f84070d69000e12b80291b260a2c14684d904c600540048003146e23d44bb89ff013a090c1b38363015e0b7c2ab82008007095c01482311b260a2c14684d9002a002404881cb0d0601a402e806512d61bfc1218003153a38ac54d406583960f941b1806512b102460148d9300120a3412b84d9002a230c16b8363119a0b7c22683430b4d019616f86b8802b124403c847300d20024014849100f211cc118866704ae27bc02a8105001223dc0e5871300ba000c54d84211c52409c54e400387a234648288001157e2b145618abb158200541a4834d0482000a014c029020a02440cb8091005204140328067095215dc7e888d6812f00643ce40918052062c08284a91b26098c14682b31bda182c287808f8a920b4a014c0291b2501be11f82a707b500a60378263011e062c33380290cb20a42047c2630122023c04b8243202a0a9c6cb409782fa08fc3109014811f023c014882f00e60c1c3c5409189b2)))) (q (q (ReplayFast.packedGroup 6 0xae021849b007e0204033802b004200ec31b874b00ee35bc22b873e807700fc0408067055a3f4401d86930906110c1d2836b1d91010e086803f010201e40214081807e00ac461802111ee367c2fe850f11ee28e43a74043807e00ac02188e5055a00844348f1b14710176099876100b900fe0158801054e1ff4019c021137900ae01583bb006604cc08685d1001d00ce01583bb0042043401981ef00ba1402019c00300661d843f6403380560eec086802101160174043889e805700ac010803302660b0c01f4033805600cc02fc00300af0024278403382e2224c03588cf0006231c0838033076a14fc46e855d0b3a0774434403f803e224c0b8810d0552319a015c021005605c4086806b00c6233c05e813312de2f72015c00900be00aa014c05d0069009e0868ca88043020413d82810342009c135866f005e00847e880568043098c3b0800300e2126c3ea87e7010a00a410e82cf0fc61054230811f004200fc81a8cae80af0204013827b050206843b0800304d619bc038805703661ee202bc49900ce3b140868135083e06a46574027850209ec04081a104fe022c02b814b005e04340498741004e0232049c14b04fe0a043a7826306da129c17d838d004e0f1a046c28104fe18dc040827b034209ac337808b0e9e126476282a70e8e383c3a54057850209fc13d80810342022c3a7802f055a019c3a0874f005e0edc39f8457017a015a045c0030ec10206140800e80f3138c09a865e809f10e421b8094801f02040278009001e045c03382611d0a04641748261005e0ed417b8d74809f003c08b804f007201e4044815f011501e6040807904c212cc0054079807202040078125022e01e41c783a7011a04640428e84811b12842c980950a32101c2e9837d0b8211ac8464079810200ac0048039026601e40078117011700bc0868087875e31ba040c15d001f003c0278087010a1e447108080810f003c09d804e81030dc41304051810a00aa027c77f00321e2a020c2c5184100ee3dd89f700760104510403b820a00ec01688688083217c0918e870c06142c32d86928077048c02089a3022215ac2fe803b13450106040892700c601043018051009d0206349812310be27dc1a08eb50b2216bc215406380063b5202fc2c1003d014609182810f75013e285812309aa1a4a020c85f1fe6288201dc123074609d47738692806f2144093884706e22092016c009009d007e00484f6802700b40724003802a002400f803707ae00ec2598ead000e0b0400984b1005a000c426802e800712cc00a8009003e00dc1eb8007020a120c756838d05820a6400984b109363d9440588790502000c74e81390082178440d85591ca500ee00a800907b200de00f82c104b600540048035206208740d5813f050205e2016c0ef01ae038c01980ce803f00540048691003e00b41238f0f20760742016c4b1003e158c00a800900c6020200fc015001212c4259802d003e3c0c7e58147010100b600a8009043a01ec25982471e1e036c81d8dc7037208a200ac01510d2004c2598171017a043411f82a500a2036c5f684ef17bd00560168013006e00ec00a83a32142432201bc037002a00b4140810d0082091c2a4808518c900b600984b3005900ee01d80150906122c02a8013096640ec14484ef06f200b201dc015090600de0ad80850a2100b60868115005d006e1c7807d049900560098085021a32b41d580dd01dd004e01680150966006c467817110d2004c11f82a509de40ec123866c802700b400a8869096608fc00d88cf096205c415280b9058224840098a06802b002434884b30962006c004805f053200dc00a803b047e004c42e89f5142601b409c8086802708fc236801301d2283472c807112b5005625984b1001200dc0978923124e2494241823f000e10e400a906b07ae07042f181ab0a16098c7da403b8246041401d84cb00a9021e3358cc90d962d4a02fc009003612cc02f807b010e22443fa8e791189021e00484b32076091c2d28d0280bf0a941518806803705dc2598037005a12cc34986910012006c08181eb10d100b61dd84b1096600b409180e9047e017c09882a5021a01447898087015e01c481d809f084613bc2058cae810f12cc016812302620a9411f83bb0962046c074808b0aea1544330812f0582021473e405f848e12cc0168123047e0eec02f8130805b0eec259802d010e205c002885e810f0eec01682470966169402fc2a5021a014663284ef18b100b61dd84b1096611f4043908f00be0144016903b09de05643db810d0ff100b6028847d010e423c2598693073e023413f85a90bfa143c016408d89661d02028c4b108fa021c847805f09660a04020803500a213bc4698ccb1121021e259826305120234349839f0ca617f4287802d010e235c448823f0d3100b60ac8741005a12ba046c3bb02b5021e25983a30afa17ec29d80f90d2501462be85fd0a1e17e42a584b30d2610cc4938a39100d00de0428036808340ec14484ef006900ee46b8a15124e041403884c1141d00a6084827b0342098c0a0866f0076050c13f874f00e21f543f387e3056e128c11f85c8801b26240148983047e00344c680b5054e43343bf4029931202d401488ab001a263413f8633130d00a601480b5001a263428c84070596261a014c00d131a02d424184a91266) (q (ReplayFast.packedGroup 6 0x1a00ac01500662f7a009c013007a009c010801b0a92091c00280ff010a3032010c027007a15241238013004202cc4b781f700c6019c0324021800a00840548c5902022c8a010c0ab020203fc58a40138042001401e80130f9e091c2a490cf208500a604283d6802700bc002803d0026068414c802700be00a40848f3f001900a61db8067005100be01e82470a92043409e8c64802700f40028299048e15240138021006e03f4017801301a100de5a68b0901e605245a2402f98122dfc079814917fd009e0428026805310a408d4027807a091c2a48d20804b04dc822402184b6139c01b401d8032013c04b879909be1e8200dc0850a9202e2008c003001d000600d8fd3001e0044867808902a240ac00080d91f7a06bc0028f2d003a008407e8b8101e22a32010cb0b01e2298200ecd3715be34ac5dc8b590cf2305200dc089001e00140a8801b0de2139c824401b848e003c044834f0a9218aa00ac03302022c4a009c0d9000100460738000800f004c0144005801a001c002801100060054410848b00423cf42fb85551e42047c2bf88851fea3df443b840721c1005603f8006802302140038039000b001400a8831000a005400d8835000e003421c8483002202142fb857f047e3df41e1906b080e20ac3c4851909e639bc00e401b802a001441884e3001a005400380210a12183200ac01b00ce017c00a800c8037022c0178157026a009a005c1cb1a320872002c0070042002c002829b215e15c4047400b800a006c00e800700163a3c0968519005e0b7c20390af0bc63df442080250cb5002e0028007004238fc0588007001612cc01f887306e2216201fc007000a42bc2f1800d078601f2002c007000a001c2418489003600744398007090600bc01f865b108100fe74782df025a001c2418841004b00842f883571c7a10bc1d285fd0a1e17e42c4829b065a016c71a8198803705dc1288050800f003400d80a3000e01bc090401b800e006c053800d02420094319401b803601c40648237005e09e401f84952052048201fc007054e0dba01cc089002d0016241848b00a9000e001805700720b04002800d0cc60d4c0868085193900e600184f8800b021401c8041007e067c271800512de01ec02240398116010412386d100723192020c00d033e02b4030800c807f019c0cf800309c613d4075825f00f60434035847f000a0ff40dc83830182188c1a8403982e2067c7808ea916a608740368046800b00342278007012200142418345038e00840db403381fe05b200dc14f000d004e0aa816a802300847da400d8036004c024800f008600440068105090600cc26785fb0a1a17c41ab811100e639fc4d040338036004c0078043001a00440828483107626a2009c01100260944039800d020a01240198105009205ba019c483074616b41d18e7f0d1a23f2009c01b020a01240088171140e27840098a2900061d8408989608027006c0b8825100e600340828011057a0c4c0218038801b0044221883f0022110c02486930036004c019805d001900ce00884430036004c02486930756032c7208105090601c44a3862f0bd601d43f5401b8066017c00881050092010401f885d1102006c41f4041808200cc02f825100e60044082804d1c7237e4305404d820a00440b189ec808300cc02f825100e6041400887e300420a42019c08500b201240198315009a1bb403c80bd062a0414024813b1c7218142ae8763127612640fd8040809b004408284831386078c026800e80f3041402489a10276287202cc1050022002400f82c300b204741c690c680bb0ac402e40758746143473f405d801e0274088404d802227b44e1844320c10126026801100420124082856d04cd0126128807300ce1c2a021c0110746105a009c35d00230044009804d01a9004e02180ef00220ec40094045821a06e2021c0110026038c06283bb0361004e0338044802303bc072805d01aa012402283ab0086017406a804901ca02f400882c112de0a9410d40118026039405e805d01aa035c00180e5009201141d580e3002201b403d8b1c80930024024405d820a03941db80bd010a064a024c0ef01ca02f407183b503260412021c0d304da043a01bca43033500d66a88b7901f630ca019c92f05dd001e003810a803b00ac053401b8906007200bc0210069001e077804d000e005c0048058802f04c40778007017600141a1817106a6006c0428d7a802b001400a8017021605a405d834300660324048869f0c0e18142c4859b0882028c01785e5092a0d0c21d836305be0c9c2db80f5205100ce08580910d3e181c2cd82ff0882101c051851921ca029a00ac00502e20d14019886307520052019c00502e20d141d3801586a6151a002c01510a200cc40a803f000a049a019c037024e12640f290950065005601b803f0086005442881270042211c01b803f02e21d8402e4043824e008442a82a7008500de024803680bb20546ce85e30a16367c41b4049904a0a6c02e8855104a01d4024881480eb049c01081f90ae23694428405d824e209401f81710cae20da021c03f02e2049c42383a9094e13a441b860308863d1201fc03f071a049c4288483106e00848498d9e807f049c428803f001200ce0198854807f016442a8851024e00ce1538032807701d4640402b8056017401080850069) (ReplayFast.packedGroup 3 0x5601080168003006c0004009801a001e0338009000a3c0c7e98007010a0062003c085002a097c12d80670012001c0b3804b0045006601a814d00322d8200ac00900ce3f4c7818005010a005400f85090105006607e8c20802b00b4162400980ce0022003c0010026021400340098012398c04283d8801300340048015000900260048702802b25bc00a8e8d005225bc00a8299001a009c12f8031005600647ce835f06c201a422d801d02520fca00cc02b12de41240069041004a006439e827f02c900ae4b78013004f003c012834f2081008600782b505c20684144802a801700ac0058cac802b00547cd401b8026))) (q (ReplayFast.packedGroup 2 0x40078003000e0424002811b076e0aec80a4007801e001c00b825b0022001400581a11e7a17dc2ae8eec801700040078003000a01dc003903b00150046000800f00061efc003801480030004008810900a6004c0074001800e0054003800f000600043f3801302c2120c3a7905d0fb9001e00880070a09) (q (ReplayFast.packedGroup 1 0x2dc102803b014a3702003c00509ce001c04282ab02ea06e2003c00b000e004c034400b89ce00142828003069e1bc40129040800f0d3c0a94001801a) (ReplayFast.packedGroup 0 0x8009021a001c00280cd067a0294282800301d900160038005010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21719 : (runProg 6 (evenMask 217) (s21719,get4 s21719 0) p21719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h32 h64 h78 h79 h91 h96 h106 h109 h110 h111 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u101 := (R (R (R (R u109 (R Z2342 u105 105) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2344 u105 105) 109) u110 110) u111 111) u125 125)
  have u118 := (R u117 (R u101 Z2740 101) 117)
  have u119 := (R u117 (R u101 Z2744 101) 117)
  have u113 := (R u117 (R u101 Z2747 101) 117)
  have u85 := (R u117 (R u101 Z2751 101) 117)
  have u69 := (R u101 (R u77 (R u65 Z219 65) 77) 101)
  have u13 := (R u77 Z599 77)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u117 (R u109 (R u101 Z1905 101) 109) 117)
  have u103 := (R u117 (R u109 (R u101 Z1911 101) 109) 117)
  have u97 := (R u117 (R u109 (R u101 Z1914 101) 109) 117)
  have good : Claims4 f s21719 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4920 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1314,(R (R Z5748 u103 103) u120 120),Z1314,Z1314⟩,⟨(R (R Z2660 u113 113) u119 119),Z7239,(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,Z3881⟩,⟨⟨(R u4 Z340 4),(R (R Z5053 u79 79) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1516 32),Z6746,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2946,(R (R Z7460 u16 16) u64 64),Z2946,Z2946⟩,Z4250⟩,⟨⟨Z725,(R Z5224 u103 103),Z725,Z725⟩,⟨(R u4 Z1831 4),(R (R Z6880 u64 64) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7702 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩,Z4690⟩,⟨⟨Z1090,(R Z5525 u102 102),Z1090,Z1090⟩,⟨Z2223,Z7043,Z2223,Z2223⟩,⟨Z3644,(R Z7840 u111 111),Z3644,Z3644⟩,(R (R Z4815 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4951 u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u27 Z1346 27),(R Z5815 u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7264 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R u1 Z396 1),Z5082,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1557 32),(R Z6784 u16 16),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 Z3002 57),(R (R Z7480 u16 16) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4410 u124 124)⟩,⟨⟨Z882,Z5278,Z882,Z882⟩,⟨Z1937,(R Z6934 u16 16),Z1937,Z1937⟩,⟨Z3376,(R (R Z7731 u64 64) u111 111),Z3376,Z3376⟩,(R (R Z4737 u78 78) u79 79)⟩,⟨⟨Z1130,(R Z5555 u120 120),Z1130,Z1130⟩,⟨Z2363,Z7113,Z2363,Z2363⟩,Z3726,(R (R Z4848 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4999 u79 79) u102 102) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1405 32),(R (R Z5869 u120 120) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u53 Z2760 53),(R (R Z7422 u16 16) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4085 u79 79)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5136 u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1594,Z6824,Z1594,Z1594⟩,⟨Z3076,Z7576,Z3076,Z3076⟩,(R Z4526 u103 103)⟩,⟨⟨(R Z964 u91 91),(R (R Z5352 u102 102) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2032,Z6976,Z2032,Z2032⟩,⟨Z3465,(R (R Z7767 u64 64) u111 111),Z3465,Z3465⟩,(R Z4759 u78 78)⟩,⟨⟨Z1182,(R Z5582 u120 120),Z1182,Z1182⟩,⟨Z2459,Z7140,Z2459,Z2459⟩,Z3789,(R Z4883 u78 78)⟩⟩,⟨⟨⟨Z250,(R Z5027 u79 79),Z250,Z250⟩,⟨(R (R Z1495 u85 85) u125 125),Z6721,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R Z2881 u64 64),(R (R Z7441 u16 16) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4154⟩,⟨⟨(R u68 Z586 68),(R Z5175 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1734 u42 42),(R Z6845 u111 111),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z3209 u110 110) u118 118) u125 125),Z7654,(R (R (R Z3209 u110 110) u118 118) u125 125),(R (R (R Z3209 u110 110) u118 118) u125 125)⟩,(R Z4610 u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z5399 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2178 106),(R Z7008 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3589,(R (R Z7812 u110 110) u111 111),Z3589,Z3589⟩,(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5689 u102 102) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2576,(R Z7195 u16 16),Z2576,Z2576⟩,Z3858,(R (R Z4899 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4930 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1320,(R Z5799 u124 124),Z1320,Z1320⟩,⟨Z2667,(R Z7244 u110 110),Z2667,Z2667⟩,Z3885⟩,⟨⟨(R u4 Z353 4),Z5057,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1531,Z6752,Z1531,Z1531⟩,⟨(R u57 Z2951 57),(R Z7466 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4278⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5231 u120 120),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1838 4),Z6890,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z3325,(R Z7711 u64 64),Z3325,Z3325⟩,(R (R Z4710 u120 120) u124 124)⟩,⟨⟨Z1100,(R (R Z5529 u102 102) u124 124),Z1100,Z1100⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z7071 u16 16),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3675,(R (R Z7847 u64 64) u111 111),Z3675,Z3675⟩,(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4972 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u27 Z1358 27),(R Z5849 u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u53 Z2721 53),(R Z7279 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5087,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u32 Z1561 32),(R (R Z6790 u16 16) u111 111),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7485 u16 16) u64 64) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z4472 u102 102) u103 103)⟩,⟨⟨Z899,Z5283,Z899,Z899⟩,⟨(R Z1947 u37 37),(R Z6940 u16 16),(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨Z3386,Z7749,Z3386,Z3386⟩,(R (R Z4744 u78 78) u79 79)⟩,⟨⟨Z1143,(R Z5568 u120 120),Z1143,Z1143⟩,⟨Z2407,Z7119,Z2407,Z2407⟩,Z3756,(R (R Z4854 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5005 u79 79) u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6077,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2807 53),(R Z7426 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4099 u79 79)⟩,⟨⟨Z546,(R Z5142 u103 103),Z546,Z546⟩,⟨(R u32 Z1607 32),(R Z6828 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4540 u103 103) u120 120)⟩,⟨⟨(R Z969 u91 91),(R (R Z5360 u102 102) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2042,Z6985,Z2042,Z2042⟩,⟨Z3530,(R Z7784 u111 111),Z3530,Z3530⟩,(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R u32 Z1196 32),(R (R Z5654 u102 102) u103 103),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7146,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3823,(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z279 u69 69) u78 78) u102 102),(R (R Z5039 u79 79) u124 124),(R (R (R Z279 u69 69) u78 78) u102 102),(R (R (R Z279 u69 69) u78 78) u102 102)⟩,⟨(R u32 Z1503 32),(R Z6728 u111 111),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u57 Z2914 57),(R Z7446 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4168⟩,⟨⟨(R u68 Z592 68),(R Z5179 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1782,(R Z6853 u111 111),Z1782,Z1782⟩,⟨(R Z3234 u64 64),(R Z7672 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4650⟩,⟨⟨(R u68 Z1012 68),(R Z5404 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7018 u110 110),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3595,(R Z7820 u111 111),Z3595,Z3595⟩,(R Z4785 u78 78)⟩,⟨⟨(R u121 Z1271 121),(R (R (R Z5702 u102 102) u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2602,(R (R Z7199 u16 16) u111 111),Z2602,Z2602⟩,Z3862,(R Z4903 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4938 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1331,Z5805,Z1331,Z1331⟩,⟨Z2673,Z7251,Z2673,Z2673⟩,(R Z3982 u78 78)⟩,⟨⟨(R u68 Z367 68),Z5064,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6758,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7472 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4304 u124 124)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5247 u102 102) u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1854 68),(R Z6898 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z3341,(R Z7719 u110 110),Z3341,Z3341⟩,(R Z4722 u124 124)⟩,⟨⟨Z1116,(R Z5535 u103 103),Z1116,Z1116⟩,⟨(R Z2264 u42 42),(R Z7076 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3684,(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4976 u79 79) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1366 27),(R Z5853 u120 120),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u53 Z2729 53),(R (R Z7287 u110 110) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z461,Z5109,Z461,Z461⟩,⟨(R u27 Z1565 27),Z6795,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z3036 121),Z7506,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4498 u102 102) u120 120)⟩,⟨⟨Z913,(R Z5308 u120 120),Z913,Z913⟩,⟨Z1984,(R (R Z6945 u16 16) u64 64),Z1984,Z1984⟩,⟨Z3424,(R Z7756 u111 111),Z3424,Z3424⟩,(R (R (R Z4748 u78 78) u79 79) u124 124)⟩,⟨⟨Z1154,(R Z5573 u120 120),Z1154,Z1154⟩,⟨Z2411,(R Z7125 u111 111),Z2411,Z2411⟩,Z3762,(R (R Z4858 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5009 u79 79) u103 103) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1447,Z6493,Z1447,Z1447⟩,⟨(R u53 Z2817 53),(R (R Z7431 u16 16) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4113 u79 79)⟩,⟨⟨(R u4 Z560 4),Z5159,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6834,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z3180 u64 64),(R Z7604 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4548 u103 103)⟩,⟨⟨(R u4 Z978 4),(R Z5366 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2052,Z6990,Z2052,Z2052⟩,⟨Z3540,(R (R Z7795 u64 64) u111 111),Z3540,Z3540⟩,(R Z4768 u78 78)⟩,⟨⟨(R Z1229 u96 96),(R (R (R Z5660 u102 102) u103 103) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2500,(R Z7164 u111 111),Z2500,Z2500⟩,Z3829,(R (R Z4891 u78 78) u124 124)⟩⟩,⟨⟨⟨Z303,(R (R Z5043 u79 79) u120 120),Z303,Z303⟩,⟨Z1507,Z6736,Z1507,Z1507⟩,⟨(R u57 Z2922 57),(R Z7451 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4190⟩,⟨⟨Z670,(R (R Z5187 u120 120) u124 124),Z670,Z670⟩,⟨(R (R Z1813 u97 97) u103 103),Z6861,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R Z7684 u64 64) u110 110),(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R (R Z3258 u111 111) u119 119) u125 125)⟩,Z4670⟩,⟨⟨(R u53 Z1027 53),Z5410,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2193,Z7025,Z2193,Z2193⟩,⟨Z3615,(R (R Z7827 u110 110) u111 111),Z3615,Z3615⟩,(R Z4792 u78 78)⟩,⟨⟨Z1299,(R Z5718 u103 103),Z1299,Z1299⟩,⟨(R Z2610 u113 113),Z7221,(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3873,(R (R Z4909 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4945 u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1338,(R (R Z5811 u120 120) u124 124),Z1338,Z1338⟩,⟨Z2679,(R Z7256 u64 64),Z2679,Z2679⟩,(R Z3996 u78 78)⟩,⟨⟨(R u68 Z377 68),Z5071,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1553,(R Z6763 u64 64),Z1553,Z1553⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7476 u16 16) u111 111),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R Z4380 u103 103)⟩,⟨⟨(R u65 Z840 65),(R Z5259 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z6910,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z3355,(R Z7724 u111 111),Z3355,Z3355⟩,Z4732⟩,⟨⟨(R (R Z1125 u85 85) u118 118),(R Z5540 u103 103),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u106 Z2279 106),(R (R Z7081 u16 16) u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3691,(R (R Z4843 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4993 u79 79) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u27 Z1396 27),(R Z5860 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u53 Z2755 53),(R Z7401 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4048 u78 78)⟩,⟨⟨(R Z487 u78 78),(R Z5129 u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1570 27),Z6812,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z3072,(R Z7556 u64 64),Z3072,Z3072⟩,(R Z4510 u102 102)⟩,⟨⟨(R u27 Z935 27),Z5335,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z2000 u37 37),Z6964,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z3454,(R Z7760 u111 111),Z3454,Z3454⟩,(R Z4752 u78 78)⟩,⟨⟨(R (R Z1177 u85 85) u119 119),(R Z5578 u124 124),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z2421,(R Z7133 u110 110),Z2421,Z2421⟩,Z3780,(R (R Z4872 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5023 u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1474,Z6714,Z1474,Z1474⟩,⟨(R u53 Z2821 53),(R Z7435 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4134⟩,⟨⟨(R u68 Z577 68),Z5163,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z6838 u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z3197,Z7637,Z3197,Z3197⟩,Z4598⟩,⟨⟨(R u4 Z989 4),(R Z5372 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6997 u110 110),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3572,Z7801,Z3572,Z3572⟩,(R Z4775 u78 78)⟩,⟨⟨(R (R Z1233 u96 96) u120 120),(R (R Z5676 u102 102) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7190 u16 16),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3833,(R (R Z4895 u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z329 u69 69) u79 79) u103 103),(R (R Z5047 u79 79) u120 120),(R (R (R Z329 u69 69) u79 79) u103 103),(R (R (R Z329 u69 69) u79 79) u103 103)⟩,⟨(R u32 Z1512 32),Z6740,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u121 Z2930 121),(R Z7456 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4238 u120 120)⟩,⟨⟨(R (R Z676 u13 13) u16 16),Z5194,(R (R Z676 u13 13) u16 16),(R (R Z676 u13 13) u16 16)⟩,⟨(R u4 Z1822 4),Z6872,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R Z3263 u111 111) u119 119) u125 125),Z7695,(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z3263 u111 111) u119 119) u125 125)⟩,(R Z4679 u120 120)⟩,⟨⟨Z1078,(R Z5415 u124 124),Z1078,Z1078⟩,⟨Z2202,(R (R Z7035 u64 64) u111 111),Z2202,Z2202⟩,⟨Z3620,(R Z7834 u111 111),Z3620,Z3620⟩,(R (R Z4796 u78 78) u124 124)⟩,⟨⟨Z1308,(R Z5723 u103 103),Z1308,Z1308⟩,⟨Z2634,Z7232,Z2634,Z2634⟩,Z3877,(R Z4915 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4923 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1315,(R (R Z5749 u103 103) u120 120),Z1315,Z1315⟩,⟨(R (R Z2661 u113 113) u119 119),Z7241,(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,Z3882⟩,⟨⟨(R u4 Z341 4),(R (R Z5054 u79 79) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1518,(R Z6747 u64 64),Z1518,Z1518⟩,⟨(R u57 Z2947 57),(R Z7461 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4266 u102 102)⟩,⟨⟨(R (R Z728 u13 13) u16 16),Z5226,(R (R Z728 u13 13) u16 16),(R (R Z728 u13 13) u16 16)⟩,⟨(R u4 Z1834 4),(R Z6883 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7704 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩,Z4692⟩,⟨⟨Z1095,(R Z5526 u102 102),Z1095,Z1095⟩,⟨Z2224,Z7044,Z2224,Z2224⟩,⟨Z3645,(R (R Z7841 u64 64) u111 111),Z3645,Z3645⟩,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4967 u79 79) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u27 Z1347 27),Z5838,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2715 u120 120),Z7272,(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z4014 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z5084 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z6786 u16 16),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7482 u16 16) u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4414⟩,⟨⟨Z887,Z5280,Z887,Z887⟩,⟨Z1939,(R Z6935 u16 16),Z1939,Z1939⟩,⟨Z3382,(R Z7732 u64 64),Z3382,Z3382⟩,(R (R (R Z4739 u78 78) u79 79) u102 102)⟩,⟨⟨Z1132,(R Z5556 u124 124),Z1132,Z1132⟩,⟨Z2364,(R Z7115 u111 111),Z2364,Z2364⟩,Z3727,(R (R Z4850 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5000 u79 79) u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1407 32),(R (R Z5870 u120 120) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u53 Z2761 53),(R Z7423 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4088 u79 79)⟩,⟨⟨(R Z543 u91 91),(R Z5137 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z6825 u110 110),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R Z3077 u64 64),Z7579,(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4528 u103 103)⟩,⟨⟨Z966,(R Z5354 u102 102),Z966,Z966⟩,⟨Z2033,(R Z6981 u64 64),Z2033,Z2033⟩,⟨Z3467,(R Z7768 u64 64),Z3467,Z3467⟩,(R Z4761 u78 78)⟩,⟨⟨(R u32 Z1184 32),(R Z5583 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2465,(R Z7141 u110 110),Z2465,Z2465⟩,Z3801,(R Z4884 u78 78)⟩⟩,⟨⟨⟨Z251,(R Z5028 u79 79),Z251,Z251⟩,⟨Z1500,Z6722,Z1500,Z1500⟩,⟨(R Z2883 u64 64),(R Z7442 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4165⟩,⟨⟨(R u68 Z587 68),Z5176,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1752 106),(R Z6847 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z3211,(R Z7656 u110 110),Z3211,Z3211⟩,(R Z4612 u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z5400 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z7009,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨Z3591,(R (R Z7814 u64 64) u110 110),Z3591,Z3591⟩,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5690 u102 102) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2581,(R Z7196 u16 16),Z2581,Z2581⟩,Z3859,(R (R Z4900 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4933 u79 79) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,Z5800,Z1322,Z1322⟩,⟨Z2668,(R Z7245 u111 111),Z2668,Z2668⟩,Z3886⟩,⟨⟨(R u68 Z361 68),Z5059,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1533,Z6753,Z1533,Z1533⟩,⟨(R u57 Z2953 57),(R Z7468 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4290⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5232 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),Z6891,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z3331,Z7712,Z3331,Z3331⟩,(R (R Z4712 u120 120) u124 124)⟩,⟨⟨Z1102,(R Z5530 u102 102),Z1102,Z1102⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z7072 u16 16),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3677,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3677,Z3677⟩,(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4973 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z1363 27),(R Z5850 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u53 Z2722 53),(R Z7280 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4034 u78 78) u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z5103 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1562 32),(R Z6791 u16 16),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 Z3013 57),(R (R Z7486 u16 16) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4478 u102 102)⟩,⟨⟨Z905,(R Z5294 u120 120),Z905,Z905⟩,⟨(R Z1948 u37 37),(R (R Z6942 u16 16) u110 110),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z3413,(R Z7750 u110 110),Z3413,Z3413⟩,(R (R Z4745 u78 78) u79 79)⟩,⟨⟨Z1146,(R Z5569 u124 124),Z1146,Z1146⟩,⟨Z2408,Z7122,Z2408,Z2408⟩,Z3758,(R (R (R Z4855 u78 78) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5006 u79 79) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6425,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u53 Z2808 53),(R Z7428 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4104 u79 79)⟩,⟨⟨(R u4 Z548 4),(R (R Z5144 u103 103) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1608 32),Z6829,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7588,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4542 u103 103) u124 124)⟩,⟨⟨Z970,(R Z5361 u102 102),Z970,Z970⟩,⟨Z2044,Z6986,Z2044,Z2044⟩,⟨Z3531,(R Z7787 u110 110),Z3531,Z3531⟩,(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u32 Z1197 32),(R (R Z5656 u102 102) u103 103),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2497,(R Z7160 u111 111),Z2497,Z2497⟩,Z3826,(R Z4888 u78 78)⟩⟩,⟨⟨⟨Z281,(R Z5040 u79 79),Z281,Z281⟩,⟨(R u32 Z1504 32),Z6731,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 Z2917 57),(R Z7447 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z5180 u124 124),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1787,(R Z6855 u64 64),Z1787,Z1787⟩,⟨(R Z3235 u64 64),(R Z7677 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4652⟩,⟨⟨(R u68 Z1013 68),Z5407,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z7021 u64 64),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨Z3596,Z7821,Z3596,Z3596⟩,(R (R Z4787 u78 78) u102 102)⟩,⟨⟨(R u121 Z1279 121),(R (R Z5703 u102 102) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2607 u113 113) u118 118),(R Z7200 u16 16),(R (R Z2607 u113 113) u118 118),(R (R Z2607 u113 113) u118 118)⟩,Z3863,(R Z4904 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4940 u79 79) u102 102),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1335,(R Z5807 u120 120),Z1335,Z1335⟩,⟨Z2674,Z7252,Z2674,Z2674⟩,(R Z3984 u78 78)⟩,⟨⟨(R u68 Z371 68),Z5066,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6759,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 Z2979 121),(R (R Z7473 u16 16) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4306⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5251 u102 102),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1857 68),(R Z6902 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z3351,(R Z7720 u111 111),Z3351,Z3351⟩,(R Z4725 u124 124)⟩,⟨⟨Z1119,(R Z5537 u103 103),Z1119,Z1119⟩,⟨(R Z2268 u42 42),(R (R Z7078 u16 16) u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3686,(R (R (R Z4838 u78 78) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4977 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1367 27),(R Z5854 u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u53 Z2732 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4042 u78 78)⟩,⟨⟨(R Z462 u42 42),Z5110,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u27 Z1566 27),Z6798,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z3037 121),Z7512,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4502 u102 102) u124 124)⟩,⟨⟨Z914,(R Z5328 u102 102),Z914,Z914⟩,⟨Z1986,Z6953,Z1986,Z1986⟩,⟨Z3425,Z7757,Z3425,Z3425⟩,(R (R Z4749 u78 78) u79 79)⟩,⟨⟨Z1160,(R Z5574 u124 124),Z1160,Z1160⟩,⟨Z2418,(R Z7127 u64 64),Z2418,Z2418⟩,Z3763,(R Z4869 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5010 u79 79) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1469,Z6497,Z1469,Z1469⟩,⟨(R u53 Z2818 53),(R Z7432 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4114 u79 79)⟩,⟨⟨(R u4 Z561 4),Z5160,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6835 u110 110),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7615 u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4550 u103 103)⟩,⟨⟨(R u4 Z980 4),(R (R Z5369 u103 103) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6991 u64 64),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z3564,(R Z7796 u64 64),Z3564,Z3564⟩,(R Z4770 u78 78)⟩,⟨⟨(R (R Z1230 u96 96) u120 120),(R (R Z5661 u102 102) u103 103),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z7167 u110 110) u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3830,(R Z4892 u78 78)⟩⟩,⟨⟨⟨Z304,(R (R Z5044 u79 79) u124 124),Z304,Z304⟩,⟨Z1509,Z6737,Z1509,Z1509⟩,⟨(R u57 Z2927 57),(R (R Z7452 u16 16) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4206 u102 102)⟩,⟨⟨Z671,(R Z5188 u120 120),Z671,Z671⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6862 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z3259 u119 119) u125 125),(R (R Z7686 u64 64) u111 111),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩,Z4672⟩,⟨⟨(R u53 Z1032 53),(R (R Z5412 u120 120) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2194,(R Z7026 u64 64),Z2194,Z2194⟩,⟨Z3616,(R (R Z7829 u64 64) u110 110),Z3616,Z3616⟩,(R Z4793 u78 78)⟩,⟨⟨Z1300,(R Z5720 u103 103),Z1300,Z1300⟩,⟨(R (R Z2611 u113 113) u118 118),(R Z7226 u64 64),(R (R Z2611 u113 113) u118 118),(R (R Z2611 u113 113) u118 118)⟩,Z3874,(R (R Z4910 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4948 u79 79) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1339,(R Z5812 u120 120),Z1339,Z1339⟩,⟨Z2683,Z7259,Z2683,Z2683⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R u68 Z378 68),Z5074,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z6781 u16 16),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2999,(R Z7477 u16 16),Z2999,Z2999⟩,Z4398⟩,⟨⟨(R u65 Z851 65),(R Z5261 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),(R Z6913 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z3359,(R (R Z7727 u110 110) u111 111),Z3359,Z3359⟩,(R (R Z4733 u78 78) u79 79)⟩,⟨⟨(R (R Z1126 u85 85) u118 118),(R Z5541 u103 103),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R u106 Z2281 106),Z7083,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3696,(R (R (R Z4845 u78 78) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4995 u79 79) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u27 Z1398 27),(R (R Z5863 u120 120) u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u53 Z2756 53),(R Z7411 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4057 u79 79)⟩,⟨⟨Z493,(R Z5132 u102 102),Z493,Z493⟩,⟨(R u27 Z1571 27),Z6818,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z3073 u64 64),Z7567,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4512 u102 102)⟩,⟨⟨Z940,(R Z5336 u120 120),Z940,Z940⟩,⟨(R Z2001 u37 37),Z6965,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3456,(R Z7762 u64 64),Z3456,Z3456⟩,(R Z4754 u78 78)⟩,⟨⟨(R (R Z1178 u85 85) u119 119),Z5579,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z2454,(R Z7134 u111 111),Z2454,Z2454⟩,Z3784,(R (R Z4873 u78 78) u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5024 u79 79),Z228,Z228⟩,⟨(R u77 Z1476 77),(R Z6716 u16 16),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u53 Z2822 53),(R Z7438 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4136⟩,⟨⟨(R u68 Z580 68),Z5172,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z6842,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u125 125),(R Z7639 u110 110),(R (R (R Z3205 u110 110) u118 118) u125 125),(R (R (R Z3205 u110 110) u118 118) u125 125)⟩,Z4604⟩,⟨⟨(R u4 Z990 4),Z5385,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7000 u64 64),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3574,(R Z7805 u111 111),Z3574,Z3574⟩,(R Z4777 u78 78)⟩,⟨⟨(R (R Z1234 u96 96) u120 120),(R (R Z5677 u102 102) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7191 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3835,(R Z4896 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z333 u69 69) u79 79) u103 103),(R (R Z5048 u79 79) u124 124),(R (R (R Z333 u69 69) u79 79) u103 103),(R (R (R Z333 u69 69) u79 79) u103 103)⟩,⟨(R u32 Z1513 32),Z6742,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 Z2934 121),(R (R Z7457 u16 16) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4241 u124 124)⟩,⟨⟨Z722,(R Z5204 u120 120),Z722,Z722⟩,⟨(R u4 Z1825 4),(R Z6873 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z3293,(R Z7696 u64 64),Z3293,Z3293⟩,(R Z4682 u124 124)⟩,⟨⟨Z1079,(R Z5416 u124 124),Z1079,Z1079⟩,⟨Z2207,(R Z7036 u64 64),Z2207,Z2207⟩,⟨Z3633,(R Z7836 u64 64),Z3633,Z3633⟩,(R Z4797 u78 78)⟩,⟨⟨Z1310,(R (R Z5734 u103 103) u120 120),Z1310,Z1310⟩,⟨Z2635,(R Z7234 u110 110),Z2635,Z2635⟩,Z3878,(R (R Z4917 u79 79) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4925 u79 79) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1317,(R (R Z5751 u103 103) u124 124),Z1317,Z1317⟩,⟨(R (R Z2665 u113 113) u119 119),Z7242,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,Z3883⟩,⟨⟨(R u4 Z346 4),(R (R Z5055 u79 79) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1519,(R Z6749 u16 16),Z1519,Z1519⟩,⟨(R u57 Z2948 57),(R Z7462 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4270 u103 103)⟩,⟨⟨(R (R Z729 u13 13) u16 16),Z5228,(R (R Z729 u13 13) u16 16),(R (R Z729 u13 13) u16 16)⟩,⟨(R u4 Z1836 4),(R Z6886 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7706,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,(R Z4694 u120 120)⟩,⟨⟨Z1097,(R Z5527 u102 102),Z1097,Z1097⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z7068 u16 16),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3647,(R Z7842 u64 64),Z3647,Z3647⟩,(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4968 u79 79) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z1349 27),(R (R Z5847 u120 120) u124 124),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7274 u110 110),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R Z4022 u78 78)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5085 u124 124),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z6787 u16 16),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R u57 Z3010 57),(R (R (R Z7483 u16 16) u110 110) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4418⟩,⟨⟨Z895,(R Z5281 u120 120),Z895,Z895⟩,⟨Z1942,(R Z6936 u16 16),Z1942,Z1942⟩,⟨Z3384,(R Z7747 u64 64),Z3384,Z3384⟩,(R (R (R Z4740 u78 78) u79 79) u103 103)⟩,⟨⟨Z1135,Z5557,Z1135,Z1135⟩,⟨Z2368,(R Z7117 u64 64),Z2368,Z2368⟩,Z3729,(R (R Z4852 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5001 u79 79) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5871 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u53 Z2762 53),(R Z7424 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4096 u79 79)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5139 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6826 u111 111),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z3078 u64 64),Z7582,(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4530 u103 103)⟩,⟨⟨(R Z967 u91 91),(R Z5356 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2038,Z6982,Z2038,Z2038⟩,⟨Z3495,(R Z7778 u110 110),Z3495,Z3495⟩,(R Z4762 u78 78)⟩,⟨⟨Z1186,(R Z5584 u124 124),Z1186,Z1186⟩,⟨(R Z2475 u64 64),(R Z7142 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3803,(R (R Z4885 u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z275 u69 69) u78 78),(R Z5037 u79 79),(R (R Z275 u69 69) u78 78),(R (R Z275 u69 69) u78 78)⟩,⟨(R u32 Z1501 32),Z6724,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2884 u64 64),(R (R Z7443 u16 16) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4166⟩,⟨⟨(R u68 Z589 68),Z5177,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6850,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z3232 u64 64),(R Z7657 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4618⟩,⟨⟨(R u68 Z1008 68),Z5401,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z7010,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨Z3593,(R Z7817 u64 64),Z3593,Z3593⟩,(R Z4782 u78 78)⟩,⟨⟨(R u121 Z1268 121),(R (R Z5694 u102 102) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2582,(R Z7197 u16 16),Z2582,Z2582⟩,Z3860,(R (R Z4901 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4934 u79 79) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1325,Z5802,Z1325,Z1325⟩,⟨Z2671,(R Z7247 u64 64),Z2671,Z2671⟩,(R (R Z3974 u78 78) u79 79)⟩,⟨⟨(R u68 Z365 68),(R Z5061 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1535,Z6754,Z1535,Z1535⟩,⟨(R u57 Z2955 57),(R (R Z7470 u16 16) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4298 u120 120)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5233,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1851 68),Z6892,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z3337,Z7713,Z3337,Z3337⟩,(R Z4714 u120 120)⟩,⟨⟨Z1113,(R Z5531 u102 102),Z1113,Z1113⟩,⟨Z2242,(R Z7073 u16 16),Z2242,Z2242⟩,⟨Z3680,(R (R Z7851 u64 64) u110 110),Z3680,Z3680⟩,(R (R Z4823 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4974 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z1364 27),(R Z5851 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u53 Z2723 53),(R Z7282 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5104 u103 103),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u32 Z1563 32),(R (R Z6792 u16 16) u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4486 u102 102)⟩,⟨⟨Z908,(R Z5295 u124 124),Z908,Z908⟩,⟨(R Z1949 u37 37),(R (R Z6943 u16 16) u111 111),(R Z1949 u37 37),(R Z1949 u37 37)⟩,⟨Z3417,(R Z7751 u111 111),Z3417,Z3417⟩,(R (R Z4746 u78 78) u79 79)⟩,⟨⟨Z1150,Z5570,Z1150,Z1150⟩,⟨Z2409,Z7123,Z2409,Z2409⟩,Z3759,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5007 u79 79) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6469,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2809 53),(R Z7429 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4106 u79 79) u120 120)⟩,⟨⟨(R u4 Z554 4),(R Z5147 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),Z6830,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z3158,(R Z7596 u64 64),Z3158,Z3158⟩,(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u4 Z973 4),(R Z5362 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,(R Z6988 u110 110),Z2046,Z2046⟩,⟨Z3536,(R (R Z7791 u110 110) u111 111),Z3536,Z3536⟩,(R Z4766 u78 78)⟩,⟨⟨(R u32 Z1200 32),(R (R Z5657 u102 102) u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2498,(R Z7162 u64 64),Z2498,Z2498⟩,Z3827,(R Z4889 u78 78)⟩⟩,⟨⟨⟨Z301,(R Z5041 u79 79),Z301,Z301⟩,⟨Z1505,(R Z6733 u16 16),Z1505,Z1505⟩,⟨(R u57 Z2918 57),(R (R Z7449 u16 16) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4178 u124 124)⟩,⟨⟨(R (R (R u77 (R Z646 u69 69) 77) u78 78) u79 79),Z5181,(R (R (R u77 (R Z646 u69 69) 77) u78 78) u79 79),(R (R (R u77 (R Z646 u69 69) 77) u78 78) u79 79)⟩,⟨Z1788,Z6857,Z1788,Z1788⟩,⟨Z3237,(R Z7681 u64 64),Z3237,Z3237⟩,(R Z4658 u120 120)⟩,⟨⟨(R u68 Z1015 68),(R Z5408 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2189,(R Z7023 u110 110),Z2189,Z2189⟩,⟨Z3613,(R Z7822 u64 64),Z3613,Z3613⟩,(R (R Z4788 u78 78) u103 103)⟩,⟨⟨(R Z1282 u91 91),(R (R Z5704 u102 102) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2608 u113 113) u118 118),(R (R Z7201 u16 16) u64 64),(R (R Z2608 u113 113) u118 118),(R (R Z2608 u113 113) u118 118)⟩,Z3866,(R Z4905 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4941 u79 79) u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1336,(R Z5808 u124 124),Z1336,Z1336⟩,⟨Z2677,(R Z7253 u110 110),Z2677,Z2677⟩,(R Z3986 u78 78)⟩,⟨⟨(R u68 Z372 68),Z5067,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6760 u110 110),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7474 u16 16),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4310⟩,⟨⟨(R u1 Z814 1),(R (R Z5254 u102 102) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z6906,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z3352,(R Z7722 u64 64),Z3352,Z3352⟩,(R Z4726 u124 124)⟩,⟨⟨(R Z1123 u85 85),(R (R Z5538 u103 103) u120 120),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u106 Z2269 106),(R (R Z7079 u16 16) u111 111),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3689,(R (R Z4840 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4978 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨(R u53 (R Z2736 u37 37) 53),(R Z7292 u64 64),(R u53 (R Z2736 u37 37) 53),(R u53 (R Z2736 u37 37) 53)⟩,(R Z4044 u78 78)⟩,⟨⟨(R Z464 u42 42),Z5113,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1568,Z6800,Z1568,Z1568⟩,⟨(R u121 Z3039 121),Z7540,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4506 u102 102)⟩,⟨⟨Z916,(R Z5329 u103 103),Z916,Z916⟩,⟨Z1995,Z6959,Z1995,Z1995⟩,⟨Z3427,(R Z7758 u64 64),Z3427,Z3427⟩,(R (R Z4750 u78 78) u79 79)⟩,⟨⟨Z1163,Z5575,Z1163,Z1163⟩,⟨Z2419,Z7131,Z2419,Z2419⟩,Z3776,(R Z4870 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5011 u79 79) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1470 u13 13),(R Z6589 u111 111),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u53 Z2819 53),(R (R Z7433 u16 16) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4116 u79 79)⟩,⟨⟨(R u4 Z566 4),(R Z5161 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6836 u111 111),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R Z3182 u64 64),(R Z7620 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4552 u103 103)⟩,⟨⟨(R u4 Z984 4),(R (R Z5370 u103 103) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6994,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z3566,Z7797,Z3566,Z3566⟩,(R (R Z4772 u78 78) u102 102)⟩,⟨⟨(R Z1231 u120 120),(R (R Z5662 u102 102) u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7169 u64 64) u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3831,(R Z4893 u78 78)⟩⟩,⟨⟨⟨Z306,(R Z5045 u79 79),Z306,Z306⟩,⟨Z1510,Z6738,Z1510,Z1510⟩,⟨(R u57 Z2928 57),(R Z7454 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4210 u103 103)⟩,⟨⟨Z672,(R Z5189 u120 120),Z672,Z672⟩,⟨(R Z1816 u103 103),Z6863,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7691,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩,(R Z4677 u120 120)⟩,⟨⟨(R u53 Z1038 53),(R Z5413 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2196,(R Z7028 u111 111),Z2196,Z2196⟩,⟨Z3617,(R (R Z7831 u64 64) u111 111),Z3617,Z3617⟩,(R Z4794 u78 78)⟩,⟨⟨Z1302,(R (R Z5721 u103 103) u120 120),Z1302,Z1302⟩,⟨Z2613,Z7228,Z2613,Z2613⟩,Z3875,(R Z4912 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4949 u79 79) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1340,(R Z5813 u120 120),Z1340,Z1340⟩,⟨Z2684,(R Z7261 u110 110),Z2684,Z2684⟩,(R (R Z4004 u78 78) u102 102)⟩,⟨⟨(R u68 Z379 68),(R Z5076 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1555 32),(R Z6782 u16 16),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z3000 57),(R (R Z7478 u16 16) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4406 u120 120)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z5264 u103 103) u120 120),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨(R u68 Z1864 68),(R Z6914 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z3373,(R Z7728 u110 110),Z3373,Z3373⟩,(R (R Z4734 u78 78) u79 79)⟩,⟨⟨(R (R Z1127 u85 85) u118 118),Z5552,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R Z2293 u124 124),Z7095,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3719,(R (R (R Z4846 u78 78) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4997 u79 79) u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5864 u120 120),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u53 Z2757 53),(R Z7417 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4076 u79 79) u102 102)⟩,⟨⟨(R u27 Z512 27),(R (R Z5134 u102 102) u120 120),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u27 Z1572 27),Z6821,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z3074 u64 64),Z7568,(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4518 u103 103)⟩,⟨⟨Z944,(R Z5337 u124 124),Z944,Z944⟩,⟨(R Z2003 u37 37),(R Z6970 u64 64),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z3462,(R (R Z7763 u110 110) u111 111),Z3462,Z3462⟩,(R (R Z4756 u78 78) u102 102)⟩,⟨⟨(R (R Z1179 u85 85) u119 119),Z5580,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z2455,(R Z7136 u64 64),Z2455,Z2455⟩,Z3786,(R Z4874 u78 78)⟩⟩,⟨⟨⟨Z248,(R (R Z5025 u79 79) u120 120),Z248,Z248⟩,⟨(R u77 Z1479 77),Z6719,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2878,(R Z7439 u16 16),Z2878,Z2878⟩,(R Z4144 u102 102)⟩,⟨⟨(R u68 Z581 68),Z5173,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1668 1),Z6843,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z3206 u118 118) u125 125),Z7641,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩,(R Z4606 u120 120)⟩,⟨⟨(R u68 Z999 68),(R Z5387 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2176 106),Z7001,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3575,Z7806,Z3575,Z3575⟩,(R Z4778 u78 78)⟩,⟨⟨Z1235,(R Z5678 u102 102),Z1235,Z1235⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7192 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3837,(R Z4897 u78 78)⟩⟩,⟨⟨⟨Z334,(R (R (R Z5051 u79 79) u120 120) u124 124),Z334,Z334⟩,⟨(R u32 Z1514 32),Z6743,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u121 Z2938 121),(R (R Z7458 u16 16) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4242 u124 124)⟩,⟨⟨Z723,(R Z5205 u124 124),Z723,Z723⟩,⟨(R u4 Z1827 4),(R Z6875 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7699,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩,Z4686⟩,⟨⟨Z1082,(R (R Z5521 u102 102) u103 103),Z1082,Z1082⟩,⟨Z2210,(R Z7038 u16 16),Z2210,Z2210⟩,⟨Z3635,(R (R Z7837 u110 110) u111 111),Z3635,Z3635⟩,(R Z4798 u78 78)⟩,⟨⟨Z1311,(R (R Z5735 u103 103) u124 124),Z1311,Z1311⟩,⟨Z2639,(R Z7237 u64 64),Z2639,Z2639⟩,Z3879,(R (R Z4918 u79 79) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4928 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1319,(R Z5798 u120 120),Z1319,Z1319⟩,⟨Z2666,Z7243,Z2666,Z2666⟩,Z3884⟩,⟨⟨(R u4 Z347 4),(R Z5056 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1520,Z6750,Z1520,Z1520⟩,⟨(R u57 Z2950 57),(R (R Z7464 u16 16) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4272 u103 103)⟩,⟨⟨(R Z730 u16 16),Z5229,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u4 Z1837 4),Z6889,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7710,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,(R Z4698 u124 124)⟩,⟨⟨Z1098,(R (R Z5528 u102 102) u120 120),Z1098,Z1098⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7070 u16 16),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3651,(R (R Z7843 u110 110) u111 111),Z3651,Z3651⟩,(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4970 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z1353 27),(R Z5848 u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7275 u111 111),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u65 Z421 65),Z5086,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z6789 u16 16) u110 110),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u57 Z3011 57),(R (R Z7484 u16 16) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4470 u102 102) u103 103)⟩,⟨⟨Z897,(R Z5282 u124 124),Z897,Z897⟩,⟨(R Z1945 u37 37),(R Z6937 u16 16),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z3385,Z7748,Z3385,Z3385⟩,(R (R Z4742 u78 78) u79 79)⟩,⟨⟨Z1137,Z5567,Z1137,Z1137⟩,⟨Z2406,Z7118,Z2406,Z2406⟩,Z3732,(R (R Z4853 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5003 u79 79) u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6017 u111 111),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2763 53),(R Z7425 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4097 u79 79)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5141 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6827,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7586,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4538 u103 103) u120 120)⟩,⟨⟨(R Z968 u91 91),(R (R Z5359 u102 102) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2040,Z6983,Z2040,Z2040⟩,⟨Z3505,(R Z7783 u110 110),Z3505,Z3505⟩,(R Z4763 u78 78)⟩,⟨⟨(R u32 Z1191 32),Z5586,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7144 u64 64),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3806,(R (R Z4886 u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z276 u69 69) u78 78) u102 102),(R (R Z5038 u79 79) u120 120),(R (R (R Z276 u69 69) u78 78) u102 102),(R (R (R Z276 u69 69) u78 78) u102 102)⟩,⟨(R u32 Z1502 32),Z6725,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2885 u64 64),(R Z7444 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4167⟩,⟨⟨(R u68 Z590 68),Z5178,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,⟨(R Z3233 u64 64),(R Z7666 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4620⟩,⟨⟨(R u68 Z1010 68),Z5402,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z7013 u111 111),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨Z3594,(R Z7819 u110 110),Z3594,Z3594⟩,(R Z4783 u78 78)⟩,⟨⟨(R u121 Z1270 121),(R Z5697 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2585,(R (R Z7198 u16 16) u110 110),Z2585,Z2585⟩,Z3861,(R (R Z4902 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4935 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1326,(R Z5804 u124 124),Z1326,Z1326⟩,⟨Z2672,Z7250,Z2672,Z2672⟩,(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R u68 Z366 68),(R Z5062 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1544,Z6757,Z1544,Z1544⟩,⟨(R u121 Z2977 121),(R (R Z7471 u16 16) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4302 u124 124)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5234,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1853 68),Z6895,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z3339,(R Z7715 u111 111),Z3339,Z3339⟩,(R Z4718 u120 120)⟩,⟨⟨Z1114,(R Z5533 u103 103),Z1114,Z1114⟩,⟨Z2248,(R Z7075 u16 16),Z2248,Z2248⟩,⟨Z3683,(R (R Z7852 u64 64) u111 111),Z3683,Z3683⟩,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4975 u79 79) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1365 27),Z5852,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u53 Z2725 53),(R Z7283 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z440,Z5106,Z440,Z440⟩,⟨(R u27 Z1564 27),Z6794,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7488 u16 16) u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4490 u102 102)⟩,⟨⟨Z911,(R (R Z5307 u120 120) u124 124),Z911,Z911⟩,⟨Z1982,(R Z6944 u16 16),Z1982,Z1982⟩,⟨Z3422,(R Z7753 u64 64),Z3422,Z3422⟩,(R (R (R Z4747 u78 78) u79 79) u120 120)⟩,⟨⟨Z1151,Z5571,Z1151,Z1151⟩,⟨Z2410,(R Z7124 u110 110),Z2410,Z2410⟩,Z3761,(R (R Z4857 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5008 u79 79) u103 103) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6471,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u53 Z2810 53),(R (R Z7430 u16 16) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4109 u79 79) u124 124)⟩,⟨⟨(R u4 Z555 4),Z5158,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1617 32),Z6833,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z3179 u64 64),Z7599,(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4546 u103 103)⟩,⟨⟨(R u4 Z976 4),(R Z5364 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2050,(R Z6989 u111 111),Z2050,Z2050⟩,⟨Z3539,(R (R Z7793 u64 64) u110 110),Z3539,Z3539⟩,(R Z4767 u78 78)⟩,⟨⟨(R u32 Z1202 32),(R (R (R Z5659 u102 102) u103 103) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2499,(R Z7163 u110 110),Z2499,Z2499⟩,Z3828,(R (R Z4890 u78 78) u120 120)⟩⟩,⟨⟨⟨Z302,(R Z5042 u79 79),Z302,Z302⟩,⟨Z1506,Z6734,Z1506,Z1506⟩,⟨(R u57 Z2920 57),(R (R Z7450 u16 16) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4182⟩,⟨⟨Z669,Z5182,Z669,Z669⟩,⟨Z1799,(R Z6860 u111 111),Z1799,Z1799⟩,⟨Z3244,(R (R Z7682 u110 110) u111 111),Z3244,Z3244⟩,Z4666⟩,⟨⟨(R u68 Z1016 68),(R Z5409 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2191,(R Z7024 u111 111),Z2191,Z2191⟩,⟨Z3614,(R Z7824 u111 111),Z3614,Z3614⟩,(R Z4790 u78 78)⟩,⟨⟨Z1288,(R (R Z5706 u102 102) u124 124),Z1288,Z1288⟩,⟨(R (R Z2609 u113 113) u118 118),Z7220,(R (R Z2609 u113 113) u118 118),(R (R Z2609 u113 113) u118 118)⟩,Z3868,(R Z4907 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4943 u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1337,Z5809,Z1337,Z1337⟩,⟨Z2678,(R Z7254 u111 111),Z2678,Z2678⟩,(R Z3988 u78 78)⟩,⟨⟨(R u68 Z373 68),(R Z5070 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6761 u111 111),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 Z2981 121),(R (R Z7475 u16 16) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4374 u102 102)⟩,⟨⟨(R u1 Z823 1),(R (R Z5255 u102 102) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1860 68),Z6908,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z3353,(R Z7723 u110 110),Z3353,Z3353⟩,Z4730⟩,⟨⟨(R (R Z1124 u85 85) u118 118),(R (R Z5539 u103 103) u124 124),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u106 Z2270 106),(R Z7080 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3690,(R (R Z4842 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4991 u79 79) u102 102) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5859 u120 120),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u53 Z2754 53),(R Z7400 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u106 Z476 106),Z5114,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1569,Z6806,Z1569,Z1569⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7554 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R Z4508 u102 102)⟩,⟨⟨Z917,Z5333,Z917,Z917⟩,⟨(R Z1998 u37 37),Z6962,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z3430,(R Z7759 u110 110),Z3430,Z3430⟩,(R Z4751 u78 78)⟩,⟨⟨Z1172,(R Z5577 u120 120),Z1172,Z1172⟩,⟨Z2420,Z7132,Z2420,Z2420⟩,Z3778,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5022 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1471 u13 13),Z6713,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u53 Z2820 53),(R Z7434 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4126⟩,⟨⟨(R u68 Z574 68),(R Z5162 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6837,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z3183,Z7633,Z3183,Z3183⟩,Z4596⟩,⟨⟨(R u4 Z987 4),(R Z5371 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6995,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z3568,(R Z7800 u111 111),Z3568,Z3568⟩,(R (R Z4773 u78 78) u103 103)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),(R Z5673 u102 102),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7172 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3832,(R (R Z4894 u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z328 u69 69) u79 79),(R Z5046 u79 79),(R (R Z328 u69 69) u79 79),(R (R Z328 u69 69) u79 79)⟩,⟨(R u32 Z1511 32),Z6739,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 Z2929 57),(R Z7455 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4234⟩,⟨⟨(R (R Z673 u13 13) u16 16),(R Z5191 u124 124),(R (R Z673 u13 13) u16 16),(R (R Z673 u13 13) u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6871 u111 111),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u125 125),(R Z7693 u110 110),(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R (R Z3261 u111 111) u119 119) u125 125)⟩,(R Z4678 u120 120)⟩,⟨⟨Z1076,(R Z5414 u120 120),Z1076,Z1076⟩,⟨Z2198,(R (R Z7031 u110 110) u111 111),Z2198,Z2198⟩,⟨Z3619,(R Z7832 u64 64),Z3619,Z3619⟩,(R (R Z4795 u78 78) u120 120)⟩,⟨⟨Z1305,(R (R Z5722 u103 103) u124 124),Z1305,Z1305⟩,⟨Z2623,Z7229,Z2623,Z2623⟩,Z3876,(R Z4914 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4950 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u27 Z1343 27),(R Z5814 u124 124),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7262 u111 111),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,(R (R Z4006 u78 78) u103 103)⟩,⟨⟨(R u1 Z389 1),(R Z5077 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1556 32),(R Z6783 u16 16),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 Z3001 57),(R (R Z7479 u16 16) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4408 u120 120)⟩,⟨⟨Z864,(R (R Z5265 u103 103) u124 124),Z864,Z864⟩,⟨Z1935,(R Z6916 u64 64),Z1935,Z1935⟩,⟨Z3375,(R (R Z7729 u64 64) u110 110),Z3375,Z3375⟩,(R (R Z4735 u78 78) u79 79)⟩,⟨⟨Z1129,Z5554,Z1129,Z1129⟩,⟨Z2362,Z7112,Z2362,Z2362⟩,Z3721,(R (R Z4847 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4998 u79 79) u102 102) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5866 u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u53 Z2758 53),(R Z7418 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4080 u79 79) u103 103)⟩,⟨⟨Z515,(R (R Z5135 u102 102) u124 124),Z515,Z515⟩,⟨Z1573,Z6823,Z1573,Z1573⟩,⟨(R Z3075 u64 64),Z7571,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4520 u103 103)⟩,⟨⟨Z956,Z5338,Z956,Z956⟩,⟨Z2030,Z6973,Z2030,Z2030⟩,⟨Z3463,(R (R Z7765 u64 64) u110 110),Z3463,Z3463⟩,(R (R Z4757 u78 78) u103 103)⟩,⟨⟨(R (R Z1181 u85 85) u119 119),(R (R Z5581 u120 120) u124 124),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z2456,Z7139,Z2456,Z2456⟩,Z3787,(R Z4875 u78 78)⟩⟩,⟨⟨⟨Z249,(R (R Z5026 u79 79) u124 124),Z249,Z249⟩,⟨(R u77 Z1485 77),Z6720,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2880 u64 64),(R (R Z7440 u16 16) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4146 u103 103)⟩,⟨⟨(R u68 Z583 68),(R Z5174 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1712,(R Z6844 u110 110),Z1712,Z1712⟩,⟨(R (R Z3207 u110 110) u125 125),(R Z7642 u64 64),(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩,(R Z4608 u120 120)⟩,⟨⟨(R u68 Z1002 68),Z5389,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2177 106),(R Z7005 u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3577,(R Z7807 u64 64),Z3577,Z3577⟩,(R Z4779 u78 78)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z5679 u102 102),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2560,(R Z7193 u16 16),Z2560,Z2560⟩,Z3854,(R (R (R Z4898 u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5052 u79 79) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1515 32),(R Z6745 u111 111),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R Z7459 u16 16),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125)⟩,Z4246⟩,⟨⟨Z724,(R Z5223 u102 102),Z724,Z724⟩,⟨(R u4 Z1828 4),(R (R Z6878 u110 110) u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7701 u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,Z4689⟩,⟨⟨Z1088,(R Z5523 u102 102),Z1088,Z1088⟩,⟨Z2215,Z7042,Z2215,Z2215⟩,⟨Z3641,(R (R Z7839 u64 64) u110 110),Z3641,Z3641⟩,(R (R Z4814 u78 78) u102 102)⟩,⟨⟨Z1312,(R (R (R Z5747 u103 103) u120 120) u124 124),Z1312,Z1312⟩,⟨Z2649,Z7238,Z2649,Z2649⟩,Z3880,(R Z4919 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21719 ok21719)
