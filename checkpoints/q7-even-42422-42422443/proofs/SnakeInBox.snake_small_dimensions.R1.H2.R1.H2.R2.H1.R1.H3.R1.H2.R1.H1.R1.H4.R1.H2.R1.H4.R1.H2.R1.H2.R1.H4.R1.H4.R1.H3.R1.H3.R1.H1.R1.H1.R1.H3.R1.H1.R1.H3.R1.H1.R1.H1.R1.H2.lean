import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30984 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 990869992742436876) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 999903583498125374) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 13690994764) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606491847) (lf 140750105985038) (lf 131406606491847) (lf 131406606491847)) (lf 17248919761)) (node (node (lf 3422773267) (lf 954875276826345500) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740181) (lf 124809334849548) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 120958896750614) (lf 52232641372183) (lf 52232641372183)) (lf 1024123)) (node (node (lf 85232590957988797898440714) (lf 963864884700430380) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819218590) (lf 103365904982064) (lf 12819218590) (lf 12819218590)) (node (lf 69825364451407) (lf 846777896155938854) (lf 69825364451407) (lf 69825364451407)) (lf 3326229))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 6442926134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 990893082486964236) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 140752388063326) (lf 2056431) (lf 2056431))) (node (node (lf 42334217805837) (lf 95666571755566) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994319) (lf 1144027563506270286) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448525) (lf 1153006176934510612) (lf 14027448525) (lf 14027448525)) (lf 958515)) (node (node (lf 83418980732527781374738436) (lf 15435874332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 1022439170734014478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1153043560464629782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124)) (node (node (lf 10551960982613777367054) (lf 98967723868206) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8338874188302428700867) (lf 124807724630084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818512) (lf 1153022671488221232) (lf 193520556818512) (lf 193520556818512)) (lf 3260709))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 138546787336246) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 990906276626694156) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072813) (lf 999920076709412932) (lf 2072813) (lf 2072813))) (node (node (lf 81605370723237347941498886) (lf 16912449541) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 14362083414) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916691) (lf 1044938477575929876) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 118207768879251) (lf 927828390697353246) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416516248) (lf 1130517865746268182) (lf 12416516248) (lf 12416516248)) (node (lf 119311441764505) (lf 1044938477978583066) (lf 119311441764505) (lf 119311441764505)) (lf 9445881521099734106302)) (node (node (lf 105014031999119) (lf 9371864819434403758126) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172896167501956) (lf 1022431477776384068) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 134705812644005) (lf 990906279042613296) (lf 134705812644005) (lf 134705812644005)) (lf 3244337))) (node (node (node (lf 598057) (lf 3506547) (lf 598057) (lf 598057)) (node (lf 783720904639398026) (lf 1144031961552699450) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232238784527) (lf 7010456380421731205134) (lf 52232238784527) (lf 52232238784527)) (lf 2089199)) (node (node (lf 5435957261) (lf 98962086723612) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 15435874400) (lf 11879686313) (lf 11879686313)) (node (lf 119311307415701) (lf 140752253517844) (lf 119311307415701) (lf 119311307415701)) (lf 16980549845)) (node (node (lf 12416393367) (lf 138549069316126) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 1022418281489170468) (lf 4228341807) (lf 4228341807)) (node (lf 16913244364) (lf 1153012775078117412) (lf 16913244364) (lf 16913244364)) (lf 3293449)) (node (node (lf 11476983971) (lf 1026919677798301748) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 124809335472216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 7969849224932702535736) (lf 135805189808295) (lf 135805189808295)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1135006070466101300) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 990873291277369356) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 140750643232836) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 116557158711303) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 116562057658446) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 990900779202691086) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17248886961)) (node (node (lf 14161191059) (lf 13825064988) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 1022398488803180558) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 7969849206241004863510) (lf 122610110881991) (lf 122610110881991)) (lf 2072827)) (node (node (lf 15944730714125) (lf 9371909854331165917228) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228325425) (lf 124809335144496) (lf 4228325425) (lf 4228325425)) (node (lf 69825364353055) (lf 120958896881702) (lf 69825364353055) (lf 69825364353055)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 963882476215304246) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 936852085981970444) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 8191237178713918963774) (lf 1859755) (lf 1859755))) (node (node (lf 112711552835723) (lf 442375) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 9371909876321398472788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 1153012774004375572) (lf 14027432137) (lf 14027432137)) (lf 811091)) (node (node (lf 117110136316053) (lf 9297933719155262193694) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 124807187431444) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 990883187821690906) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529118)) (node (node (lf 14966579355) (lf 95663551856686) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 16846127292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 936852088397889584) (lf 1876195) (lf 1876195)) (lf 3211559))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 15435874358) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 999920072951316492) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 990910678565584966) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 810742494416699420) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 990896381558767636) (lf 48933972254741) (lf 48933972254741)) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 116558836432926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909018) (lf 140752723296278) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 977398781112287384) (lf 8191210137324945391642) (lf 977398781112287384) (lf 977398781112287384)) (lf 17249067261)) (node (node (lf 8191210140077751713934) (lf 963865983809404974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 1044959921273897028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 999920075367235632) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473719))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 139646433181754) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 846767998940528654) (lf 114912858300615) (lf 114912858300615)) (lf 16040911055)) (node (node (lf 11879456911) (lf 1135006070465789980) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 139653278580836) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206549) (lf 846767999477399574) (lf 134705007206549) (lf 134705007206549)) (lf 16443416757)) (node (node (lf 14563877013) (lf 810742496966901804) (lf 14563877013) (lf 14563877013)) (node (lf 4228309023) (lf 124809335046180) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034775) (lf 846777896021721124) (lf 53332690034775) (lf 53332690034775)) (lf 3260685)) (node (node (lf 1351717) (lf 963869282075623476) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 140754334449752) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 990906279579484216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 125356405981236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 846766899294666764) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 120960239239248) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 98959536390151) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 8486466157483194499150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1153040261392826382) (lf 1712209) (lf 1712209)) (lf 1153052362330144944)) (node (node (lf 12013756563) (lf 1144031961552699420) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 1022413881966198798) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1153029266813255702) (lf 119311441649815) (lf 119311441649815)) (lf 208915598884980)) (node (node (lf 34636696870935) (lf 11543511084) (lf 34636696870935) (lf 34636696870935)) (node (lf 1597507) (lf 124807187726392) (lf 1597507) (lf 1597507)) (node (lf 140202699514015) (lf 1153025969352065062) (lf 140202699514015) (lf 140202699514015)) (lf 3244315))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 13825065014) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1044938477039058956) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023323630321834) (lf 8191291221909447508030) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918828891447050372) (lf 14227767303) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 138552693194836) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 846777894947979284) (lf 5839167571) (lf 5839167571)) (lf 2023669)) (node (node (lf 954862087250813060) (lf 1144001175226859550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655861) (lf 138003474448404) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 846777895350632474) (lf 53332287332425) (lf 53332287332425)) (lf 115457101795695841518534718)) (node (node (lf 12819095695) (lf 1144009971319881774) (lf 12819095695) (lf 12819095695)) (node (lf 117111747289283) (lf 17181925564) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1044938479454978096) (lf 1876069) (lf 1876069)) (lf 3326247))) (node (node (node (lf 204807) (lf 3309929) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 1144026463994478650) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 7010429358823966933006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1044956073788506192) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600770206283894702214) (lf 1135001672419213340) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 786522) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 1153029266679037972) (lf 119311307530437) (lf 119311307530437)) (lf 2007157)) (node (node (lf 1677910037) (lf 86867861782558) (lf 1677910037) (lf 1677910037)) (node (lf 139100905971885) (lf 1022431474957811738) (lf 139100905971885) (lf 139100905971885)) (node (lf 12765696389844703002650) (lf 990906277566218266) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3416479)) (node (node (lf 1294480) (lf 1144009971320176686) (lf 1294480) (lf 1294480)) (node (lf 127008023060679) (lf 1022435875957178438) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 855787295641944120) (lf 57731273252903) (lf 57731273252903)) (lf 3359035))) (node (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 15435874362) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 990888684574605326) (lf 131405666967751) (lf 131405666967751)) (lf 16040714415)) (node (node (lf 14026940557) (lf 6040240156) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1022395190134030348) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 1153018271696814102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800631)) (node (node (lf 1269787) (lf 94564040228908) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 124807187578918) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 140750106165284) (lf 53332690001999) (lf 53332690001999)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 1135006070465839156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 17181728988) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 1153040264211398712) (lf 57731273498665) (lf 57731273498665)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 139650057355316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521091) (lf 846773496364531724) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 140751985410136) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 126452897726492) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1035941170838716494) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292552) (lf 1153049057485979662) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1153051262549885104)) (node (node (lf 46731190509587) (lf 139646433181724) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 1022425976594284558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1153035863883120662) (lf 135804653068487) (lf 135804653068487)) (lf 141304224522429)) (node (node (lf 52231030431771) (lf 126455380754476) (lf 52231030431771) (lf 52231030431771)) (node (lf 13624713411) (lf 1044959920468590648) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 140752253665318) (lf 53332690018385) (lf 53332690018385)) (lf 3522847))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 117653784674358) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1153025967607234572) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 1153040264614051902) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 786439) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155279) (lf 14362034262) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 936852086518841364) (lf 6107586627) (lf 6107586627)) (lf 2007219)) (node (node (lf 84023517438318590189256710) (lf 10603675678) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 1022401787874983958) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691792317210438565912) (lf 936852086921494554) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 141304358887647)) (node (node (lf 105014032031895) (lf 95663551889454) (lf 105014032031895) (lf 105014032031895)) (node (lf 7822338331541218279556) (lf 124809335259198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 1153025970023153712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 14227767354) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 846759202847375374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 140752254074968) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 1144009971319816220) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 16912449626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 1153035863748902932) (lf 121510599237829) (lf 121510599237829)) (lf 7852564565)) (node (node (lf 5972893717) (lf 10603986974) (lf 5972893717) (lf 5972893717)) (node (lf 16912982188) (lf 138003474497562) (lf 16912982188) (lf 16912982188)) (node (lf 139103053717709) (lf 999920073890840602) (lf 139103053717709) (lf 139103053717709)) (lf 3178761)) (node (node (lf 2617548835) (lf 126455514972206) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 124809335406672) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 120958897029176) (lf 131407277777063) (lf 131407277777063)) (lf 3506491))) (node (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 116561923440716) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1153022669206519822) (lf 131405666967695) (lf 131405666967695)) (lf 17248936113)) (node (node (lf 1204243) (lf 138546787041308) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1022424876948422668) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1153022669743390742) (lf 1761367) (lf 1761367)) (lf 17114783975)) (node (node (lf 50029859659787) (lf 1135001672419328044) (lf 50029859659787) (lf 50029859659787)) (node (lf 69823216705567) (lf 1022435873809694758) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 140752253648932) (lf 69825498701855) (lf 69825498701855)) (lf 3178773)) (node (node (lf 125906229436579) (lf 113261777895476) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 6124958620587021942796) (lf 7047159881) (lf 7047159881)) (node (lf 1621353596925313064) (lf 1153043562746331192) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 9371909858729212428340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 6051198665889813790732) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 140750240579646) (lf 893003) (lf 893003))) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 125358016593996) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439662223) (lf 990896381156114446) (lf 122609439662223) (lf 122609439662223)) (lf 17248919729)) (node (node (lf 10134659219) (lf 13690830876) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 138003474382860) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 999902481436360726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1040507)) (node (node (lf 10604470418) (lf 8412679162496524402732) (lf 10604470418) (lf 10604470418)) (node (lf 17047216302) (lf 124807187660848) (lf 17047216302) (lf 17047216302)) (node (lf 52232909873183) (lf 990893084231794726) (lf 52232909873183) (lf 52232909873183)) (lf 3162391))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 475190) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1153022669072302092) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 140753059151976) (lf 1958091) (lf 1958091))) (node (node (lf 80999653353768227677749252) (lf 963865986829303854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 138552290541646) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 846766899831537684) (lf 114912858316945) (lf 114912858316945)) (lf 974947)) (node (node (lf 83418980840614172431630340) (lf 16912449564) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 140752723230734) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 846766900234190874) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212)) (node (node (lf 10671579287) (lf 918829986595913774) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 124807858847814) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 855787295105073200) (lf 1859683) (lf 1859683)) (lf 3309861))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 139646433181750) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 1153035863212032012) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 140752253911108) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590043142) (lf 16912449543) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105872015) (lf 1144031961552781398) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 140750106034196) (lf 14430134467) (lf 14430134467)) (lf 2056419)) (node (node (lf 118208171548823) (lf 927828391100006430) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 1022435872735952918) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374647496) (lf 140750106083354) (lf 119311374647496) (lf 119311374647496)) (lf 9445881521099733975230)) (node (node (lf 122606218043535) (lf 7896134300734210031662) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 1022435875822960708) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1153035865627951152) (lf 128108474179749) (lf 128108474179749)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 3539315) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 6443188282) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 990876589946519566) (lf 52232104501263) (lf 52232104501263)) (lf 1958095)) (node (node (lf 5436219409) (lf 1026919677798285340) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 16912449632) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771093) (lf 1153043560330412052) (lf 134704738771093) (lf 134704738771093)) (lf 16980549813)) (node (node (lf 14563877015) (lf 783720897055146028) (lf 14563877015) (lf 14563877015)) (node (lf 4228341791) (lf 124807187562532) (lf 4228341791) (lf 4228341791)) (node (lf 138553297895628) (lf 846773497975144484) (lf 138553297895628) (lf 138553297895628)) (lf 3326217)) (node (node (lf 12013854883) (lf 1035926877187260468) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1022439175700070488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 990896383974686776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1144013269855060020) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 990874390789013516) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 972886383780364358) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 1089543) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 963883575995449422) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 1153030365788028942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15638077617)) (node (node (lf 10403111059) (lf 1144027563506122780) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 1022399588314824718) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 990896381692985366) (lf 135804653084887) (lf 135804653084887)) (lf 2089211)) (node (node (lf 156132597514252) (lf 94564443177004) (lf 156132597514252) (lf 156132597514252)) (node (lf 175926021652528) (lf 1022439173015715888) (lf 175926021652528) (lf 175926021652528)) (node (lf 140202699579599) (lf 999902482510102566) (lf 140202699579599) (lf 140202699579599)) (lf 3293463))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 13690830902) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 972880883000999948) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056395) (lf 990900782423916606) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 475141) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 14227816532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 846773496901402644) (lf 14027432081) (lf 14027432081)) (lf 811059)) (node (node (lf 810731505810817156) (lf 86865311350814) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1130507970007253012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 846773497304055834) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 10671546511) (lf 1026916379263418414) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 124809469460574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 972880885416919088) (lf 1892579) (lf 1892579)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 16912449590) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 140752253452300) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 999920076843630662) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198697611) (lf 94561624227868) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 139652339056726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 8191210134026410508308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1859763)) (node (node (lf 963853893275631750) (lf 963857187716382750) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957843482) (lf 1130507970409906202) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311374549144) (lf 1153025968546758682) (lf 119311374549144) (lf 119311374549144)) (lf 17249059068)) (node (node (lf 10604445840) (lf 117659421818926) (lf 10604445840) (lf 10604445840)) (node (lf 98531217821732469624815622) (lf 140752723673156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 140752253747248) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178809))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292772) (lf 786490) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122609573945547) (lf 990883187016384526) (lf 122609573945547) (lf 122609573945547)) (lf 16040911023)) (node (node (lf 14026940559) (lf 3892756508) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (node (lf 134704470204565) (lf 990883187553255446) (lf 134704470204565) (lf 134704470204565)) (lf 2023543)) (node (node (lf 1515673) (lf 810742497369554988) (lf 1515673) (lf 1515673)) (node (lf 8523341879) (lf 1022439172210409508) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034767) (lf 990893084097576996) (lf 53332690034767) (lf 53332690034767)) (lf 3326221)) (node (node (lf 55528894341157) (lf 98962086772788) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 124809469722718) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1153035866164822072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 9371972909123995729972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996995) (lf 846767998806310924) (lf 5167996995) (lf 5167996995)) (node (lf 109412288176133264657432618) (lf 140751448539216) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 9060139036) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 117661569302606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 999920073085534222) (lf 53331750412365) (lf 53331750412365)) (lf 1071986469257216176)) (node (node (lf 14161240211) (lf 6443188252) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1022418280012775438) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 990900779739562006) (lf 135804250415255) (lf 135804250415255)) (lf 208915598884972)) (node (node (lf 52228882915351) (lf 1144008871808598060) (lf 52228882915351) (lf 52228882915351)) (node (lf 4765294659) (lf 1022424879901212728) (lf 4765294659) (lf 4765294659)) (node (lf 139652943757518) (lf 990906278371524646) (lf 139652943757518) (lf 139652943757518)) (lf 3277083))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 3825606697) (lf 1144027563506122806) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 140750105968652) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501029) (lf 1153035866567475262) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 14362001415) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155303) (lf 139652204838996) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 990893083023835156) (lf 6107603027) (lf 6107603027)) (lf 2056437)) (node (node (lf 1237015) (lf 927828389891883038) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1022439171136667668) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332377) (lf 990893083426488346) (lf 53332287332377) (lf 53332287332377)) (lf 141304358953199)) (node (node (lf 14966579343) (lf 918829986595946542) (lf 14966579343) (lf 14966579343)) (node (lf 125907840311491) (lf 1022424880303865918) (lf 125907840311491) (lf 125907840311491)) (node (lf 64328477483045) (lf 140750106263600) (lf 64328477483045) (lf 64328477483045)) (lf 3375405))) (node (node (node (lf 335879) (lf 3391851) (lf 335879) (lf 335879)) (node (lf 3154468899) (lf 963883575726948410) (lf 3154468899) (lf 3154468899)) (node (lf 8707800064226900869260) (lf 990873291411587086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 140752254009424) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 1144008871808172060) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 139646433230938) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 990900779605344276) (lf 121510330785989) (lf 121510330785989)) (lf 8389566565)) (node (node (lf 3825410071) (lf 1026907583170691102) (lf 3825410071) (lf 3825410071)) (node (lf 12685050028) (lf 1130517866014703642) (lf 12685050028) (lf 12685050028)) (node (lf 12765696389844702937114) (lf 1153035864151556122) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3514795)) (node (node (lf 10604445840) (lf 11677728814) (lf 10604445840) (lf 10604445840)) (node (lf 118211393151171) (lf 124809335324742) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 882808893406216248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))) (node (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 16912449594) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 1153018271159943182) (lf 114912858267791) (lf 114912858267791)) (lf 17248936169)) (node (node (lf 1450129) (lf 6442893340) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 1022401787203895308) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 846777895082197014) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798679)) (node (node (lf 32437673631771) (lf 11543167020) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148511) (lf 1022421580158320678) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701911) (lf 990896382632509476) (lf 69825498701911) (lf 69825498701911)) (lf 3260687)) (node (node (lf 88255274414894044227608580) (lf 1144013269854797876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 17181925596) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059760200) (lf 999920075904106552) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9372080995515052818484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 990888684440387596) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 122060556173406) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 229381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 13825163342) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 990874391325884436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974965)) (node (node (lf 46731190542357) (lf 786460) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 1022431474152505358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 990910675344359446) (lf 122609976533143) (lf 122609976533143)) (lf 139104127525053)) (node (node (lf 34636696838159) (lf 138550008840236) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161584323) (lf 140752723574840) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 1153043561538371622) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178789))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 14362001462) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 990899679556829196) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389500973) (lf 999920076306759742) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 1106016) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 1135024762163773526) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 972880883537870868) (lf 6107586579) (lf 6107586579)) (lf 2056439)) (node (node (lf 84023517546404981246148614) (lf 1144001175226892318) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416614568) (lf 124807187447830) (lf 12416614568) (lf 12416614568)) (node (lf 12691760790363645214744) (lf 972880883940524058) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141304358887615)) (node (node (lf 122606218076311) (lf 95663954542638) (lf 122606218076311) (lf 122606218076311)) (node (lf 8412634141899923931268) (lf 138003474792510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 7969876242132420296752) (lf 130307766132933) (lf 130307766132933)) (lf 3408175))) (node (node (node (lf 598033) (lf 3359091) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 117653784674362) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 990874390923231246) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1044957174105440350) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 98959670804508) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 17046683738) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007239381) (lf 990910675210141716) (lf 134705007239381) (lf 134705007239381)) (lf 7852564533)) (node (node (lf 5973155865) (lf 1144001175227203614) (lf 5973155865) (lf 5973155865)) (node (lf 138551150149804) (lf 1022439171539320858) (lf 138551150149804) (lf 138551150149804)) (node (lf 138553297895628) (lf 1044956070164627482) (lf 138553297895628) (lf 138553297895628)) (lf 3211529)) (node (node (lf 11208532131) (lf 138550143057966) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022439175163199568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 999902483718062136) (lf 135805324288199) (lf 135805324288199)) (lf 3522875))) (node (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 117661435084876) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439695047) (lf 855787292823371790) (lf 122609439695047) (lf 122609439695047)) (lf 16040730801)) (node (node (lf 1543675923) (lf 139646432886812) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 1022425976460066828) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775721031) (lf 855787293360242710) (lf 52232775721031) (lf 52232775721031)) (lf 17114783959)) (node (node (lf 50031738740763) (lf 112161729380396) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672815) (lf 124809335062566) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 846773498109362214) (lf 52232909938767) (lf 52232909938767)) (lf 3195157)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 6789041407241773760524) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 936853188714823742) (lf 15638257893) (lf 15638257893)) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 98962489688116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 846758103201513484) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 972885284268736580) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 138552156323916) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 1153025967741452302) (lf 131405532684431) (lf 131405532684431)) (lf 15906513073)) (node (node (lf 10403094675) (lf 113255738097692) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 1022439170599796748) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 140750106050582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007707)) (node (node (lf 10604470410) (lf 117659287601196) (lf 10604470410) (lf 10604470410)) (node (lf 17047216286) (lf 138001327194160) (lf 17047216286) (lf 17047216286)) (node (lf 69825364451359) (lf 1153022670817132582) (lf 69825364451359) (lf 69825364451359)) (lf 3211543))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 138546787074102) (lf 2751782949) (lf 2751782949)) (node (lf 927853687049044106) (lf 855787292689154060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 7969876249829001691198) (lf 1958059) (lf 1958059))) (node (node (lf 81000833945388945089052676) (lf 954862082686615559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91276186993368266130636814) (lf 139651802185806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027448521) (lf 7010510426915794632724) (lf 14027448521) (lf 14027448521)) (lf 974931)) (node (node (lf 99516071190675) (lf 17046683676) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930775) (lf 140754333843470) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 990882088310046746) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700)) (node (node (lf 10671579279) (lf 927837185984872494) (lf 10671579279) (lf 10671579279)) (node (lf 55531042054213) (lf 124809066807384) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 882808892869345328) (lf 827491) (lf 827491)) (lf 3326245))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 786486) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 990910674673270796) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941677) (lf 990906280519008326) (lf 1941677) (lf 1941677))) (node (node (lf 96216999387275) (lf 17046683655) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 125358687682646) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 7674701299961603538964) (lf 14430134419) (lf 14430134419)) (lf 2056403)) (node (node (lf 118208171532435) (lf 113260301500446) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576115739) (lf 124809334931478) (lf 34638576115739) (lf 34638576115739)) (node (lf 977398781112287384) (lf 7969849208440028119066) (lf 977398781112287384) (lf 977398781112287384)) (lf 9445881521099197104318)) (node (node (lf 122608365592727) (lf 113261375242286) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630687948871) (lf 124809335308356) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 990910677089189936) (lf 130307497435301) (lf 130307497435301)) (lf 3408183))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 125351037190202) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 1153006176531857422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1958063)) (node (node (lf 9731956877) (lf 1035926877187244060) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 17046683744) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134705007206597) (lf 990876590483390486) (lf 134705007206597) (lf 134705007206597)) (lf 16443547861)) (node (node (lf 1253525) (lf 7895990184446622285868) (lf 1253525) (lf 1253525)) (node (lf 8523341883) (lf 1022424878559035428) (lf 8523341883) (lf 8523341883)) (node (lf 138553297895628) (lf 990888686051000356) (lf 138553297895628) (lf 138553297895628)) (lf 3195149)) (node (node (lf 12013887651) (lf 12080037940) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1044959922616074328) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1153025970560024632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 12080382004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1153003977374351372) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 999907981544636486) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 95666437472284) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 963883576398102606) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125265038) (lf 990906276760911886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17248690353)) (node (node (lf 12013723795) (lf 14227767324) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1022401787338113038) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 8191210135125922136086) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065756268)) (node (node (lf 1302559) (lf 11543461932) (lf 1302559) (lf 1302559)) (node (lf 21475344440) (lf 140752723509296) (lf 21475344440) (lf 21475344440)) (node (lf 122609976598687) (lf 140750106181670) (lf 122609976598687) (lf 122609976598687)) (lf 3326231))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 1144026463994478646) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 120958896668684) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056363) (lf 7969930293024530235454) (lf 2056363) (lf 2056363))) (node (node (lf 774698310208405636) (lf 475143) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 14227865684) (lf 97318524510375) (lf 97318524510375)) (node (lf 941365585509941392) (lf 990888684977258516) (lf 941365585509941392) (lf 941365585509941392)) (lf 679987)) (node (node (lf 954846693886673028) (lf 927828389891850270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 1022424877485293588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 990888685379911706) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902398014)) (node (node (lf 12819095703) (lf 11677384750) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 127558584074344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 120958896963632) (lf 1859779) (lf 1859779)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 17046683702) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1153043559793541132) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 1153043563685855302) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198828687) (lf 954857684640038940) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 9372081014206750490710) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 1153025968144105492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1728691)) (node (node (lf 963857191877664902) (lf 117658348077086) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104749883086422042) (lf 1022424877887946778) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 119311240331416) (lf 990899680496353306) (lf 119311240331416) (lf 119311240331416)) (lf 3162371)) (node (node (lf 10604445840) (lf 9371909855430677545006) (lf 10604445840) (lf 10604445840)) (node (lf 98531217821735768226848774) (lf 140754334285892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 1153043562209460272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277113))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292748) (lf 139646433230906) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300559) (lf 1153012773601722382) (lf 114912858300559) (lf 114912858300559)) (lf 17114718415)) (node (node (lf 1187981) (lf 113254932594716) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1153012774138593302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800679)) (node (node (lf 1777817) (lf 98967589650476) (lf 1777817) (lf 1777817)) (node (lf 8523341871) (lf 1044959919126413348) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701915) (lf 936852087592583204) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 98962489425972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 138003609256030) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 990910677626060856) (lf 1908841) (lf 1908841)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 126455917625396) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107537483) (lf 7010510422517748121612) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 120960776110168) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 9060171804) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 9371909873022863589454) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 140752253468686) (lf 53331750412361) (lf 53331750412361)) (lf 1153052362329948336)) (node (node (lf 7748434236364146507923) (lf 737308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1022421578547707918) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 1153030366324899862) (lf 122609976631495) (lf 122609976631495)) (lf 1711436586065756268)) (node (node (lf 34636696870927) (lf 125355869110316) (lf 34636696870927) (lf 34636696870927)) (node (lf 97322144410151951708749891) (lf 1130517868027969592) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122609909481630) (lf 1153035864956862502) (lf 122609909481630) (lf 122609909481630)) (lf 3490077))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 963886874261880886) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 990896381021896716) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 990910678028714046) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 125351037239303) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 117654187360342) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1153022669609173012) (lf 6107619411) (lf 6107619411)) (lf 2007267)) (node (node (lf 47832447049751) (lf 86867861520414) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 1044959918052671508) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438565960) (lf 1153022670011826202) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 141304358953183)) (node (node (lf 14966841503) (lf 927837185984905262) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 1022425979815510078) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 7969849220534656024624) (lf 57731139018789) (lf 57731139018789)) (lf 3391789))) (node (node (node (lf 598023) (lf 3457387) (lf 598023) (lf 598023)) (node (lf 3959808043) (lf 13825065018) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1153002877996924942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1153043564356943952) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581174406) (lf 810743593928343580) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189365801) (lf 1144039658134208602) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785941) (lf 1153030366190682132) (lf 121510330785941) (lf 121510330785941)) (lf 8389566549)) (node (node (lf 5972893719) (lf 10603937822) (lf 5972893719) (lf 5972893719)) (node (lf 138551150149804) (lf 1022435873004388378) (lf 138551150149804) (lf 138551150149804)) (node (lf 12765696388194831515674) (lf 990910675612794906) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3547567)) (node (node (lf 1245328) (lf 125356003328046) (lf 1245328) (lf 1245328)) (node (lf 127007486173379) (lf 1022439174492110918) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 936852088934760504) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 1646737) (lf 3473789) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 17046683706) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606508239) (lf 846777894545326094) (lf 131406606508239) (lf 131406606508239)) (lf 16040927441)) (node (node (lf 1712273) (lf 126450682740764) (lf 1712273) (lf 1712273)) (node (lf 98968060313746) (lf 124807187365900) (lf 98968060313746) (lf 98968060313746)) (node (lf 9003002017000365523092) (lf 7010591492808599076886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798647)) (node (node (lf 50029859676187) (lf 1135001672419295276) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705591) (lf 1022424878693253158) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001951) (lf 999920074561929252) (lf 53332690001951) (lf 53332690001951)) (lf 3293455)) (node (node (lf 99517413499043) (lf 112162266251316) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 140752723886174) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 1044956072177893432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 117653516009526) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 1153018271025725452) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 17181671612) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 229383) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 1144027563506221134) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 1153003977911222292) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958563)) (node (node (lf 46732801187861) (lf 139646433230876) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1130517865209397262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 999920073622405142) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131228)) (node (node (lf 52228882882575) (lf 139649520484396) (lf 52228882882575) (lf 52228882882575)) (node (lf 13624729795) (lf 124807321976894) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 846777896827027504) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 1135024762163740726) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 990900779068473356) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 140752253861950) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 15301640199) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904807) (lf 1144031961552732246) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430150867) (lf 120958896734228) (lf 14430150867) (lf 14430150867)) (lf 2023651)) (node (node (lf 84023517546408279848181766) (lf 112160789856286) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416614552) (lf 1022424877619511318) (lf 12416614552) (lf 12416614552)) (node (lf 12691792317210438467608) (lf 120958896783386) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304358756543)) (node (node (lf 122606218076303) (lf 11677417518) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 1044959920871243838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 1153029268558086192) (lf 130307766132901) (lf 130307766132901)) (lf 3457327))) (node (node (node (lf 335897) (lf 3391859) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 117654187327546) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 1153003977508569102) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 140752388325470) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 98959939239964) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 15301640288) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510599237781) (lf 1153040261795479572) (lf 121510599237781) (lf 121510599237781)) (lf 7852433461)) (node (node (lf 10268893333) (lf 125354929586206) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1044959918455324698) (lf 1564735) (lf 1564735)) (node (lf 14832795852) (lf 140752253567002) (lf 14832795852) (lf 14832795852)) (lf 3227913)) (node (node (lf 11476967587) (lf 139649654702126) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1130525566220091472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 1044938479991849016) (lf 135805324288167) (lf 135805324288167)) (lf 3350935))) (node (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 13690945612) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 120958896685070) (lf 113813078204559) (lf 113813078204559)) (lf 17248919785)) (node (node (lf 1812111379) (lf 475164) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 1022431474018287628) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 891816090379272214) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 85231410240267290920763402) (lf 116559775957036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 140752723427366) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451415) (lf 990888686185218086) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 125906229502117) (lf 963869282344288308) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 846754804666581004) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 972881985733853246) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375437))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 12080332852) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 7231790286609372577804) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 999906882033008708) (lf 909411) (lf 909411))) (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (node (lf 103915460010125) (lf 139651667968076) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 1153029266276384782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17248886993)) (node (node (lf 12013707411) (lf 113256140750876) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 140752723214348) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 7674701301061115166742) (lf 122610110882003) (lf 122610110882003)) (lf 1007675)) (node (node (lf 10403070090) (lf 9298122878036193493036) (lf 10403070090) (lf 10403070090)) (node (lf 139650795946142) (lf 1022424879364341808) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418639) (lf 855787294433984550) (lf 69825364418639) (lf 69825364418639)) (lf 3227927))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 139646432919606) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 891816089708183564) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 990899682912272446) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 12080021511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 117661971955796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448465) (lf 990883187419037716) (lf 14027448465) (lf 14027448465)) (lf 974899)) (node (node (lf 117110136283283) (lf 94568603549726) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 1022408384810631188) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 7010510430214329516058) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 12819095707) (lf 963865983540707374) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 15235514556) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 891816092124102704) (lf 843875) (lf 843875)) (lf 3162407))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 15301640246) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629957) (lf 1153040261258608652) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 1153035867104346182) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124972175) (lf 10603446300) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 9371972927815693402198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 7969849205141493235732) (lf 1744981) (lf 1744981)) (lf 2056371)) (node (node (lf 711652314142883974) (lf 9371873817837565493278) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 1022439171270885398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 119311374647448) (lf 990896381961420826) (lf 119311374647448) (lf 119311374647448)) (lf 9408965512754617893054)) (node (node (lf 122608365592719) (lf 116559910174766) (lf 122608365592719) (lf 122608365592719)) (node (lf 98530627489893313900199942) (lf 1022439174357893188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 1153040263674527792) (lf 134705543946405) (lf 134705543946405)) (lf 3424567))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 737338) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 1153011674090078222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718439)) (node (node (lf 1187983) (lf 12080021532) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 138553766936676) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1153006177068728342) (lf 121510330671253) (lf 121510330671253)) (lf 16443547829)) (node (node (lf 12416393365) (lf 95669054717996) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 1022435873675477028) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1153018272636338212) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 927840484519788596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 140752723837016) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 1153030368606601272) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424579)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1144013269855109172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 990876589812301836) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 140750777450566) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 95666571690012) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 8412679181188222074958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 1153035863346249742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153052362330144976)) (node (node (lf 14161207443) (lf 14362001436) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1022408384407977998) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1153025968278323222) (lf 135804250415303) (lf 135804250415303)) (lf 1711436586065756268)) (node (node (lf 17044242358287) (lf 1144008871808548908) (lf 17044242358287) (lf 17044242358287)) (node (lf 21475344432) (lf 140754334122032) (lf 21475344432) (lf 21475344432)) (node (lf 140202699579551) (lf 990896382766727206) (lf 140202699579551) (lf 140202699579551)) (lf 3162395))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 963883575726948406) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 999902480765272076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1663147) (lf 990906279982137406) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 963883579015348302) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155307) (lf 125358553464916) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 1153018271562596372) (lf 1728595) (lf 1728595)) (lf 111830139851395718072385586)) (node (node (lf 954862087049461892) (lf 10603642910) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 124809334915092) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1153018271965249562) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544365527102)) (node (node (lf 14966579351) (lf 1135002771930923054) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 17181728956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 999902483181191216) (lf 1859747) (lf 1859747)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3260777) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 13690830906) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 6124985643284297842702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 999920077514719312) (lf 16980484269) (lf 16980484269))) (node (node (lf 6420178585566483398790) (lf 11543085084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 125351037239386) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 990899680093700116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 9371909846634584522782) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 1022425977399590938) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002698) (lf 990900780007997466) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260675)) (node (node (lf 1294488) (lf 11677679662) (lf 1294488) (lf 1294488)) (node (lf 118211393167559) (lf 1022431477910601798) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1153049059767681072) (lf 1892455) (lf 1892455)) (lf 3309881))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 15301640250) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945543) (lf 846773496498749454) (lf 122609573945543) (lf 122609573945543)) (lf 17114718383)) (node (node (lf 11879456909) (lf 117653515976732) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 139654889193596) (lf 3691405347) (lf 3691405347)) (node (lf 8117540287063797563540) (lf 846773497035620374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800663)) (node (node (lf 14564139161) (lf 9371756731943835041836) (lf 14564139161) (lf 14564139161)) (node (lf 8523341855) (lf 140752723410980) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034719) (lf 999902482375884836) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 12080070708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 127558584336488) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 8191327247407931654200) (lf 57731273498697) (lf 57731273498697)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 138550545711156) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 990883186882166796) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 999917877149286488) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 117656804573212) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 113256140849230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412305) (lf 1153043559927758862) (lf 53331750412305) (lf 53331750412305)) (lf 1153052362061512880)) (node (node (lf 1220629) (lf 138546787336220) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1022424877082640398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 990906277297782806) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719069)) (node (node (lf 52228882915343) (lf 9298185928430976794668) (lf 52228882915343) (lf 52228882915343)) (node (lf 13356277955) (lf 124809335210040) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757470) (lf 999920074696146982) (lf 139652943757470) (lf 139652943757470)) (lf 3522845))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 14227767350) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849541) (lf 8191210129628363997196) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 8191327250706466537534) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603766799) (lf 1089632) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 1026938369496268886) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839151171) (lf 855787293226024980) (lf 5839151171) (lf 5839151171)) (lf 2007251)) (node (node (lf 84022336846697872777953286) (lf 1026907583170428958) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511025036863824265240) (lf 140752723279892) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 855787293628678170) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304358953151)) (node (node (lf 87421577519247) (lf 963865983540740142) (lf 87421577519247) (lf 87421577519247)) (node (lf 125908377247941) (lf 1130517868430622782) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 990896383437815856) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 1144027563506122810) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 6124994650483552600078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 999920078051590232) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 11677319196) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 15435874394) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 990906277163565076) (lf 117112149942421) (lf 117112149942421)) (lf 8389566517)) (node (node (lf 3825410069) (lf 1144001175227154462) (lf 3825410069) (lf 3825410069)) (node (lf 16912982196) (lf 124809334964250) (lf 16912982196) (lf 16912982196)) (node (lf 104576584825607806998102042) (lf 1153040262198132762) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3383707)) (node (node (lf 1335331) (lf 9371972905825460846638) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 140754334302278) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 972880885953790008) (lf 131407277777095) (lf 131407277777095)) (lf 3473723))) (node (node (node (lf 1384601) (lf 3506557) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 954875277631717452) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 990893082621181966) (lf 122609573945487) (lf 122609573945487)) (lf 17248936145)) (node (node (lf 14027202705) (lf 442396) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1130507969470382092) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 990893083158052886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986667575)) (node (node (lf 50031738724379) (lf 11543199788) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1130517866820010022) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 1044956070835716132) (lf 69825498701903) (lf 69825498701903)) (lf 3326223)) (node (node (lf 125905692565667) (lf 7896134304032744914996) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 140754334498910) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059530792) (lf 140752253812792) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 6040272950) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 846777894411108364) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 1044957171957956702) (lf 1958115) (lf 1958115))) (node (node (lf 24740957921293) (lf 1105948) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 13825212494) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502292496) (lf 990876590349172756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 958547)) (node (node (lf 83417800140907063963435012) (lf 15301640220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 124809334865934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 140752253534230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131196)) (node (node (lf 52231030431767) (lf 8412526041208705155118) (lf 52231030431767) (lf 52231030431767)) (node (lf 14161600707) (lf 138001461510206) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818520) (lf 990893084902883376) (lf 193520556818520) (lf 193520556818520)) (lf 3227941))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 737334) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 1153030365653811212) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941733) (lf 1153043563148984382) (lf 1941733) (lf 1941733))) (node (node (lf 81605370651179753903570950) (lf 15435874311) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 1026938369496318038) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916739) (lf 999902481302142996) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 84023517546408279781031942) (lf 7896134291938117009438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716906541208) (lf 1022425977131155478) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764553) (lf 999902481704796186) (lf 119311441764553) (lf 119311441764553)) (lf 9445881521099734106334)) (node (node (lf 122608365592731) (lf 1144009971319914542) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412670172895966150788) (lf 1022425980218163268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705812644037) (lf 1153030368069730352) (lf 134705812644037) (lf 134705812644037)) (lf 3178801))) (node (node (node (lf 598041) (lf 3424627) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 14362001466) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 6125012664882062114830) (lf 44535523106831) (lf 44535523106831)) (lf 1958119)) (node (node (lf 3288473613) (lf 927840484519739420) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1144039658134208608) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 999920073488187412) (lf 134704738771141) (lf 134704738771141)) (lf 16980549861)) (node (node (lf 1253527) (lf 126454441230366) (lf 1253527) (lf 1253527)) (node (lf 4228341815) (lf 1022413883442593828) (lf 4228341815) (lf 4228341815)) (node (lf 16913244372) (lf 1153043560733065242) (lf 16913244372) (lf 16913244372)) (lf 3260681)) (node (node (lf 12013838499) (lf 9372080992216517935150) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1044959922079203408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 140750106329144) (lf 128108608413863) (lf 128108608413863)) (lf 3375425))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 1144026463994593356) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 999902480899489806) (lf 122609439694991) (lf 122609439694991)) (lf 15906709713)) (node (node (lf 1812127763) (lf 139646432919580) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 1022435872064864268) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 972880883672088598) (lf 48934106488855) (lf 48934106488855)) (lf 139654554501334)) (node (node (lf 85232590831888008332066826) (lf 963864884297777196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551768223) (lf 1022418282294476848) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909938719) (lf 1153018272770555942) (lf 52232909938719) (lf 52232909938719)) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 963869282746941492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 7010402336126691033100) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 120959031279678) (lf 909421) (lf 909421)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p30984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ee3878eef10f5201642c88049f4f15f439447158e2a1f427d2c2f50d9d3e8e4438f128f931f247cf4fa184a23a927cfc2e906620caa7cec6250d293e6e3de87d69d3b3a743574f859f0a018a7ccc6610e813e5e31282929f2b197c2f24f938b1e3cfa7c8ce950fbd212642c88489f1f1c2c15c83828ebb21943ae80629ee33dc40314f7580c63dd40f64847908e219c4394f8d90421e0e43487829f1705ac7bc485d90e221743574f8989fe22ba7c3c8230ef721ac3bd4f858eca1d6a561c0fb02712ad65fb870b156a2a5656185690ad615b454a4ac39f0a2a842bd8ac29f0b15f42c08a8c956b1c2c7c28ad30b0f2a5c2c38ab49f0b1c2c5458f83957a15c454e4a8b8ae615dc5454f818e160e127bfc163028d3df644087c790ce1f1a42fc86710be1aba412c86510491db6434876c901320243b2c86b0ec93dee0b68f7981e601f27bbc0f500f92ade2b68ab69eeb1e743ad475f80c61d7c4134f719ee21d727b9c8251ee321944054f6f85ee0ce23cfc8650f3d20d6075807c830b1bbc2be84b50aa220d442287d9110a0d2c30587308307061401181829edb0a041ac4f6b85be3da633282cc9d4f39a436a8ea69ecf0d2c7b1855689ef08b40f644ef89de1adc27b4f658c761c4a740c70505da05ec74085511ec71f6c3f288369ec31c2c37c86670e813d7e38383751d513a4e2d0882d9d2620b27aec0f303a5206e433881a9eb71f943ed47c98f92213642c884c9de71c1c1ba8ef29eb31c1c1768373068d21ee43d87d10e571c0c39586a7068d3d5e41e859e9eab3a544364ea58e0e0d7c7794e678e0e0d8c0bd8e67069218447524f53896a15a42a74f518e0e05ec2b785529ccf0d8c7334f4f8352073a7a6c87110793bde2d38ef69e971bb432987289e03210c7804f4990fa1f7a7a3c40700f91e3e434878e9e8b1d7c0314f43881a01f23e7c8390f9d141625a85048f67177c2fe47578eae1eca7a0c6430d1d3bd677a872890ab199434a461390aa184a79fc6610e7d3cf633282c89e771bec39f4f398e021bbc3964f37864e27923a8c75110dd3bd6382887b10fe1d5c3a8886d105e3bd430187129e6b106c799c0cd09153cc635c86cd09e13cbe43e882c9e031c142a985510c123c02397c7030e5d3cb603a8f2b80f20732794c6590e5d3c9e33087449e4b21bc43887e09d531bc439648438e0221ec43f87570ea221b44178ea88ea71d4c4214f238c8218c2790c6e109e1151e29685048a87150c03c85469e3f12fc260802e9e3b092417245278c8a0d6a290c5270d7e148278dc65b0e061bc41bd872a9e33198c3184f178cc6123a78ac423084200ba789c7030dda194c39545d58b4e1752788c5ab0cd20f6437e85ea9e1f1d243a04f0d847e08e42e54f0b8b5616bc10d48538c260a9c42988710f753c263a988349e0f160420b86590e061a6c34f87291d22153a782c871105d3c0e20f841d005d3a46748882e9e031a943944eff8b5a16bc017480190b2200277ec7030e553bee2d486df0c8e172a77cceef10f50cf619e86129def0f142ea4ef58e0a153c34f87109de70bb41a347fd8962140a394c7030e5110b62a7842d105a21f43fe4ef1905a3bbe43e886c8f7b21643de4eed843219ac10e4eeb809a08643358eac8ebf215c3af4ee9872e0f7215bc04d0bb20adc10d4321807a08e40ed8202862f0c5c35c83209dcf03cc0ea4ee5809a08ec1598218815b00e414080ac9dc7042408386ce9dc3199405980ad0c86023c12f86308a0f141c28586ce9dbf00ec0b3807c9dbb177c2008ec09db7076c10081ff1db31b9c18d4ed783b6080276ac31b062e1b9c12285fc9da70c6c37485bf07793b46027839d08360f6a767c5a90b5a0eea766c23b04720a4223dc47b073a0f6a765c1e104c13b261fd83fd089d397e23d8e5e9d8f106c3184ec1809a3b02762c04d047a01f2761c10502553b0610e802d07bd3afe28c85150d9d3af639e83849d77013c200807c9d730c2419c4eb7820a0c340954eb59d6202bc32882909d6703b40e54eb1807202b23cec86b0f393ab611c8eac9d5f05ac0e94ead809a076c10e4001801e000c0008063078e1d643f9c8690fe51c563ab886d0e293aae38087d10fb21d5c3a9886d106a3aa62a885530d3e3a9e30187149d4b1ab42aa4ea38e12191c36f871e9d43102c03e4e9f9d3e1c5443687570fa2216c1a3860f0d5d3a7e30086050d5e0d1c74ec85f10ce1f5274dc103025d3a66258852d0a053a5e338848e9d2b21f43e84e9390fa20ea748c75110fd3a3e249841108593a361e9802e9d17124c2d04e8985ae0e3a743c1fd052507ae2d286db0c6e07aa2e4c5a90b913a163c388650ee13a0e0f482d304d51f8e3818659082e1ca4352854e8eab1d543f14e8182f60d3a73fce63107539f63898605068d39ee0fe8e798b520edc2e64e778e061cb4397869b0bfe1c3a737c3490d4239ba739c5790e0605cc739875710da1c4434d86a10e5a0d2473ac87f0fa721c43e94e738e061f4443d83490d4e1cb2738c2eb068d07ae0f585b88b37124c2cd4e6f86961814387470d8e0620b441787570ea221b443f870d0bfe1ca2736c49d1cd71db44348806867b21c4429433b867a01dc19d4e698e0a12cc2a74e678e0a05ec1a54e658fbe398e43e887a9cc31b8439241d18142062a0e7c1cf00e2074272fc39d07c5) (ReplayFast.packedGroup 6 0xd2a739c3791ce53dc67b8849ca01f3c24442872ca01b0234758500b83ea0a42386c4b30e1940263ca818aa00b0f64243439b87360ee243ec6f90cce1cfa386c6d510fa1c342a7887f2009401e731854f200b18243945003804a0bd2800cde709fe33e27fec5e30bd218543358f0d1ffa086277ccef90e1d3ffe33585e29ffb076c2e54ffb872e0f6a7fcc70f1fef3d541a44ff5897a13b27f9c3c302661492062c25f018a0b327f8c23f04313fbe43b870e9fdb3c142a74feb87521f7403147639e121d8a7ecc6471fb13ae61d38eb89fd302440674fe780560f727abc52d10fa3d5a7f2c75b0f5e08327f1c2cd059e097410e4fe19dc604aa75bc6351d6d3ae675c8e689fbf07f418c4fdd8c761c3a43ecf050ea221f27edc13b0f061d3a7ecc6df0b913f5e04880d09fab105442c4fd38cde3cea416c82d0b3d3f462ae871c9f9f18e43874fcd8c921b941db85c89f973bc43884fb79de21c3a7c9c64d0e3d3e2e3368f3a9ecf19342ac871c9ecb03d40e64f538a12152a787c4150a9d3b862ac83bc9db709041034ed3882e153a75cc4cb0fe220c275bc3a70b6d3ad6336873e9d530e5c1ef4e69882a39a20dfc1bf1d793a9e3838f66885b1c142164e81807e3b4a73ec7011d3d39c63808e7c9cdf01247e54ac38b523eda1b9c3731d010616383818490fb1c04753487180723b82435c03d1db521a601c8eb490cf1c0473747e38b021f8a432c7071ce1218e0218ac290c31c2c7c9485b848e3e2a42cc7051ea513de01a84f690af1c047b2485182c20ce2427c70b1e1d21163818ea89073059c75b481d84863ae21a5c707069516de2d285b6823f00cc08f41ef806a07ba0f8c03503e107b601a81ec875700dc1d543a9806e0ea21d6c0370759029e01880a6814700c405140a58062029209dc043027504e60218138827f010c09f413d808604f209bc043026d048e0198122817b010405e40c18082030205fc041017d030e02080c2841f01141074211808a0842106c04504190ebe01b83ae83e700d40f94213808a084a090c03302410f2602383c88797011c1e543c7808e0f1a1e6c04707991cb6381872c8f6b21c43da481190e220423b0c87d0ec1205e43e8816802b215c00a47ef90ae1fba3d6c8570f591e8642b87a08ed3215c3b4480d90ae213a3b9c8570ee51fe642b880c8fef215c3fc47ed90ca1fb23d5c8650f551e1e43287868efb21943be47e590ca1fda3ccc7e50f311e5e3f28796902b211440e4813908a2052401c84510051e5642287948c272164309439590ce0e523f8c86710251f763ee87f090571f74415480f8fba203a3fdc7dd0ff51fae41c88508f8720e43e147af90721eba3d1c8390f451f9e43587ea8e9b21a43a647a790d21e9a357c8630d5d1d8e43086ae8ec3216c35743958fce0e52031c76300c51d6e3b080628eb31d6c031474f8eb2018a00ac74f002920be2c2837902f60d24356870306961844353860b0e6221fc438882f0aad3ca63818f28868f1c1c1a3434f8e0e0d3a1a4c70706910d36383834c8e271c0438947318e061cc22a9c7050aa5155e38285568a9f1c142a745518e0a15422aac7050aa916e62d285b89f7b013c7de4469809e11a27ddc0491f753ed63228fb49eff012c7bf4f998e163e627cac5ab1f293e8e2508fa29e9b190c7a64f6b84ae3daa793c70b1e4d3cfe3858f3e9e771c2c79d42b784760ada775c2391dd53bb60268eec815b03bc0564e618e123982786c5a91e193ba60278ee89cbf013c72f447b809e11ea76bc2391dad3b7611f8edc9d8700ec7614219809a086210dc04d04350876026821c8443013411043df809e0f7a1f1c04f07c50f7602783dc87b7013c1ed43e1809e0f823a1c70b0e851d0638587408e8b1c2c3a2473f8e161cfa3a3c70b0e8d087e026821e840300f410047218e121c82058c039016102be01c80ae83cf16bc0f343a18b5a0e82097c03b025d04b601d812c825700ec09540d38092034a2f5c5ab0bd53a6e01d8e9a8293012c0a4414b8096052a0a6c04b0299035602480d4819f012406740d180920342059c0390165051e0258146826300ec09845cb8b52172a2f4c5ab0bd1179e2d585e68bcb16ac2f245e38b56178a0ffc03d03fd081e01e8206840700f41014205807a08121ddc03f07750ee601f83b8877f00fc1df43bd807e0ef21e0c03f078117362d485cc8e4b1c2439247238e121c8a38fc7090e3d1c76384871c9f7f01247df4ccf807a333a785c04d1e153b3e01f8ece8e9b1d3400a4fcb819e024c04ac0950c613f26031811f0ef61d6a1cfc3df0b5a0e7c3674fc78d9e04547e14fc5898613140174fc38c52189c04d8efe9f8335ec6ce832719dd3efe075846d1f7511a62348fbd873a0f727ddc09501a13ee602785209f6f16bc314820305251196208849308c93ed6171887a9f67321414f8d909f6312f42794faf82da07527d6c16f06711236331848c9f47198c6a6c41b0915333e0348021040530ee6678d4d031230ea7a6c66309421a5243dc663094e1a523edc7db0fca3e8a38ac7010e29174e2d386570dea174a437cf4d10dd174e10585d28fa31c0443d47578eae1f427d5c6d30c661c3e380870e8f6f21643db4f499ae2330c17c8dde9ccb105c73447b99e921ee21c6ce6507193ea612a8ea48e231c043884e7184aa39c2777c2710c61)) (q (ReplayFast.packedGroup 6 0x1aac76fcefd1d1b39d41a34dbb9f8a427c28f81451d190f561208202879f090c10042fd8ada40ea157c03f1e8d0aa62e183c0838f198c250841b079e122c0e3870b070603341c241c78cc6128420d83cf0916190c0e386310582121c157869305fa0f54154909906750f5639b83828553198c250864308360f3c243848b055e1a4c12581c70c62024c3dc804f2116427c12c86630942190c20d83cf0916071c31882fd05820aa41c1874914e22bac4cc8a490717215c7aa8fa085fb198c250841b079e122c32181c70c62121c15786930802092c027908b07b20f542ed85fb05fa039476f838b1b76113a75ec56d139136ee04982c101ca0e0c3a4833b1d62157c12c8acf8dd23c7c279438b8126039476f809d0c86422c22483bd07161d2c73082791d612afe2b9857d159d0e2e1608093049a0d74197874906761ba427884af1e3e09641c5899b15ce276c31b8f8e87172afc8128ebd0c760e2c16b89ad1b762752812c9cb130a42347c7c2d707153af64ca89731b771b4c563c6f705da39f21c5c26d20ea0e2a55fc9bd14d6299c52f89770ad24092353c70f108e16da272c6a7068d0bf6160809308a611541de84d309ca1b3c19d82ff05fa0bc414c8260855f198c250841b079e122c24381c70c861a2412380e9211e2afc3188259055e3b9439b85e521252afe33184a108360f3c7c7848a879f12843318643079e1a4c39e81c708360abc384874a879f106c32184a10cc6092c854848908022afc250841b0cc642a42448401009e092c39e81c70c86422c1ea85fb0e961c245638631079e11542278725011a0ef46dd816706160d0a6ddc4f11e3e09741c1449f810a02fa1e7c41b0cc6190c0e3874b0e1218c425084890802092c2ac83bd079e114a24cc3f507de36ea1e7c341070601c412b8870870f126402d849e838f106c25086630b5616a436486bd070e092c2fe84010912121c0e390aa870f1af436185ab0b5e1284321841b2116198c3498387079e012407482b9038e03240e08487213e42741c143cf8cc612843218693070e16ac12386bd083642242444387870e0f3c20d8ebd091542b60b3831e879f1af436185ab0836120c07482b9079e033c754808908a50e1e20d8489090e0ae439e8386a1571cf412587b90a4a165a154c4a10836198c1548489090e42a60e38ebca14f1d6c2fcc7eb0bf1429603c807b06812afe55f85fca13701cc84d50a380e601c41a1509d8c8612843318737067642648498692a1333aa4027824b080217f437390a28553013c2e7841b0c86128433190990d26092c20085fd0b522afc245909d0e161d2439b863106761b9c1548ea921470e7c17f85cc85531ee402782a90a451ee60b083408553024c160824d016a106c845835d065e12bc25e8fc504b2428c15489db135a26f43dc89c6a147266c4bb897d12e61ee617686d50dea39f2154c65705ae0aa43dc838aa13b1284331864321321a4c2e78401049642742fe509f9f8a148a84ec41b157e122c2d4834100e2058484f909ca1431b043668522a13f428435d909ea143148c362909f8c620b041c1509d86761b9c75483df08a6173401381fd1d612afe20d873d0e961b7c19d909d1d521bfc2e682ff157d42762c68384a133091c84c909b80e20d0284cc6890b9e190c25086632132424e123841b0e161cf439b848b0572423c1e78ea908a609cc0448631019e4226844909180f20d02754c3fb1d510f3e123804f0836422c1e983cf00fa058429186b70d9a1b2425e909121260ef42295099848e173c20d86430942198c3a58709068201e415786bd21120e12157c631055e0e0a84bc1d903d9425613e8200a1273afc318848b04e6423a848c04f0b52172c75f86310d9e077424580931f892b1e38b86e10dbe0ef42274abf8e12013c1cf8ea90e2e113a55bcac7156e2afa847c2b901d20b92846c6330c76260a845c03f0072114a844c5ad0d920f7c2c6848b0382148a843ce391be20e246e34e7f8e5e39fc2d0508582d204c2841c52d023a12c4266508181da02ca83fc15f029941f607380d4a0f7047c83cc77b0f0941de3348630a0eb1ed43f048178a5a205c2a3507384623d122dcc6350b7141c61758348a0df3d14413853aa0db20fc2cf48099012029a835c6390e2541a60858148902f167c40b883aa0cf1a94304854ea0cb07f418e486782f60d8c43350638dc64186327871e83d307a41d185cca0bf1ba4367505d8cd21bf41ec85e286fb0df4422434f8e5a182c353834ea0b7196c39750598daa1c4282bc6e30e3d415612b8294a0a7095c166505184ae18c2827c17b0699413625985508b730e9c2dc4ff383fa0c7a233c1a11fe6105c32e8466a0973c543184fdf8dce3f7a824c6fd0d9d40163349004a08f1b9c2e450458c1a153a0c2c1770309410e0ae8146a08307f42e5503f84160a9a81ec5a70dea217a81dc8430e5939ee3728e7aa0731b5c38847618ec221b281bc75d0ee1151e2588546a06b18bc14a4505826a1bdc2968504a0670bb41a4503182c60532817c0ed08a540b63248200a05708f410f502980e601dc0e6502780ea0eea812c2d71b91408e03a81d2a04313c427786e50775407e374831aa03b05ac1a0501b89fe392a144c2890c6140660af8146a02f1dec3ac501583fa192c2e64fcf8daa3f3c7788e68a0270bac1a6501184a2) (ReplayFast.packedGroup 6 0x171c2f0831522460c8463388a722ea0be40958c549117078c17a4315808e322c0228c6d0b8e177c64c83d1062a1b94885832118f2222c633464b8c9617222e3c04518da011c6458b251646171c10e802903c6229428b8ec1029522960238c8b008a31b42e38ead18ce0f4418a86e5221631e44458c99080217f2445c6e5117a321c45384eb05f23152444c1632151171e0228c6d1d5a319c0228c6d047a31e403b83d1114e0be462a851d820604aa1e8c315008a31b40238c8b02662c9459186e907a2146c28b82e703c614741108fd3115222b446288bf0de20dd41968f7d1e2514760238c8b07a2146c43e8b23164a0c543748f79190a22a41b588c487a3057c1e883150dd20114636804719162c94591917a80a30c5426380471916014402a84f90a2214ec64843d1862a01ec03c80750dd2222a18ac51d008e322c459851119220f4418a8c551112321c1cb88b50dce171a444c31518aa0f440238c8b11661444648851b192e13e428e804518da13244448e9b114a45fc8be85b10642319c17c910b18f145fe0258599191e057c07a807d1d8a08e463c82f918cd3a6e2648009000a014402a82f70dc6048c3bf87ef0752109c2b28c94862b0f440238c8b0a3a01146368e9b062a1b9c63388b5190e22f464c87b3847e1eca45ec5b5117922d61cb83bc87a3011c64588b30a22324428d8c9709f214740228c6d07a210041fe83fb1d5a32646478c8718ce16642da917d0992315474d86e7116945f6004805100aa14dc1d688b98fde209a459d17d192222c4459852d1171171e28e804518da442c63c88b1114e132417c8c8718ce171c1de517d808e322c0b183ff0a9145ee0a5802b224617841ef4f7982be06b40a68147021a145a445c04518da011c6458b251646222c10e802903c6145c0a5488b808a31b40238c8b00962c9459185e12246052c44583d100f914760af804518da011c645804b164a2c8c8bd85e12246052c0a383d1035a321428e901d18f20e24639888b1ef145ee0228c6d008e322c5928b2322f600ac014810d043a145c03d83dea2f7057c0228c6d008e322c5928b230296051c28b81ad03c6321410e851d847608f4639838918f1145e28b851d0d9d3b0603c80771d8145e611e821ca2ef040c0ae814aa2eb05740b08c5505f231e28b9c1db03fd3d9e3708f66a2e303bc758516f854635ea2f4c23b049217a24cfc6d70da6267a7fec6c10d7217241cb8ffca2db05940954d238bd63fc42f14ca39a4630440c48ca29adf30bc6b782671b5d40be07a902ea2d7190c8b4c4ab22cf03b422a516581ce3fa28b1c6850cf618c28b0c0f31f5d457e125834382d60d0a8aec41b094240128adc5ab0dfa1a628acc4f3089213c282fc7730f251a6625e905e8d2f1a6430a8696a2af1c3c7788ed2a2ab00a410c515387b21bf428f4fa78dde3e9a8a8c5591cc1453e1d185b6a29b3d6c4438efc9cf31b9473c514b8e921c7a8a4c56f0b3d451e77e860b068d45163308f3aa28721244195141848a081a89fc407077544f6769913b9e1221dc389426b8e921c720f4c8010f6e10ac0f4826aa2731d24751513784a20d1a73dc6511cf544d63608318a2670edc32485cd062613d2898c4e7062d44be14c829503ea096c01749a393660dd44d14ebd8ae63af2896c3b709e941063259040a2571b5438751298052008c0a0909ea24f3b8c887512585f207b283bc3df07b63b4483b5123821e043436751218112039475880af0fbe033c88fc41b0ce2436a88ec3c722371fec3bb47e581ba02943b387e508be0f1a88cc4dd221d445e264911581f6048a22cc6150c46114a228c4590c361142889c44d087618c2888c3e70726048486c83a8a21f0594096401b8496006a107c5d1041d443632585caa217058411e833e8f63174410783cd0ff61ec2884c03101c21d3a883c40708da18c421fc5bb087e0eea882c5db0a1e0f7a7a1c029004a061a010c16b01ce0aba00dc021003605bc7a146758cfe19d431851038eca1f9c05383af04c616c41035101881a43fe2fe85cd21fb18fc2fe4ec78802177c3218ec707b943ee3fd878ca1f313241c983a8a1ef199c3a350f58eb61f0c16c50f386da43c61b08367144d1dae1d487dd0ed543be03d80770a9543b609b80110419422e042908b093d43ae0b581d4a1d310041f04d4d8cda3532873c16d21ae439603a81d4a1c719bc1bf8744a1c318543118454a1bf16646e150dd92fa14b44c250db8ca2414286cc7dd0f01435e0b6854aa1ab01e40ea50d382de0d02868c0ed1f5d433e26e854ca19b0fb43ae50cb8c9e1b8c3924445886a111431850c9845e00d402181531e89431e0ac80fb09fe04ea862c05700b20cda268c4d109be1b3a861c15101f6067409090bb017d430623980d2a17f022c0c350bd85e60cfa85dc77d0ee142e62e183bca16f044436750b581f60482859c5110a9542c612280291dc60c54857c5c1040542ae11c8218a15314440a5509d8bb617f284cc4f90a89424e082812ca11b03f40c48120a1174094053508988de146c1ed5075811602ba81dc081017e0294812c7650edd3e3e08f907902713d1e0f080770d72172c10c806700de01dc12b825f03fe0bcc01740c1810203023f0c5bf09be0ef23efc08901ca0342395c7e10fbe1f4c731872a8d571c1c35186130fae220c39546a38d46))) (q (q (ReplayFast.packedGroup 6 0xa41148d7b043a177c6d3802b045e358c5c18b850bba448c8dd86e9217236941c982f70b9e08641978103021a21ac2ec8cab00c2017407c88091b56132409187790fe60f2c27c84fb029a36bc0e281c320a52026015822f1ac608dc6d88b83170a088c01482291af608742ee912323761ba485c8da5065e040c086886b04c6177c6d3840d1011489e9138d9c9013007c00c807d2396039c07a8c1918de36a422f8808a44f05841118340a44b03b4758522381a231ba910c4270852487e0578c18a43b043c014912323de42ba90dc21d1af5486626384c90772369290bc39707f60ee290ac4410959484e2028544a423038421480a4a41f020c052520d8df6162c8e3520b87d20f1a904c24b00f9481e0b6920581ce074a901c4291b5a13646d251ad8f9e1e2a8c3c151235a461a900c0d90852118481d5069834641a28ffc08101b202fa8fec08901ca02ba8fdc501078d47e61228ebaa3ef10242a551f5820a4462866c047219947ce00c801f00f9005e00b801d00f947c6771812ca3df0c3c17f86cea3db0e641dd51eb808e0e4c7f551e9849617f28f3c3971d520f6c33485e4a3cb02340478630a3c7170c1dd50b9880e42e28f0c2a3017945ce11c9172a3bf117c05f51dd831e0a7c05e51db831e127a867c033219d4766019815907ea433a8ebc1ab224147561c985d10791474e0408429014d2df63228b7ca3a31b8439051cf81ca3ac28e6c4bd0a51472e01c80ed00f920261f780dd08520204404849c88db11b423c8630a3930f9c1c983c707521f9c3fa51c78cda1d1a8e2c36110c93e2e2c58f8aa1970d4486542bb88fa121431842b185620aec31851c387ca01d43f490f9084e02ba8e0c4ff027146fe07e82f9023d46f620085df1f7946ee2e08320a37301141f685d10eb61ebc1085073805a080a7ddc03502aa010c1fc907288ff11fc7dd51b78e321d2a8dac48307b546ce01280ce83e308940ec81f0a363092c12185caa35f120c7eb51ada0f204828d5c07100ea15228d4c4ad0c86115a8d3c0930562034a8d2c3fb09063fea750c0f71d41468e15a821b004a034a8d0c03707e23d128cfc403087a139c1dc5199810a02f2633c31109d2319a8c9c291052e03bc057518581223bfa50aca1517212d9e8c28b670635462e0a8918781f604da5efd18717920fbc5ef50cf9e8a1dfc0904a118106028a170d18b0c9e1ad450882e10e4a464c31486cb23363b8418d83d5052e03bc7d743d58b5216bc1ea4ee182d2433a5f2cee107750b863278a110d6a1c948c582e117ca18a436585a90b5e466414b919d04820c6c101519d8b5216b427383bd233701d486a51999422193c35a872523160b845f280ef1d9f112486a8ece97cb18a436585a90b5e16b435a8295052211248c18ecf063601ec1014b7982ba040c09642e18c9e1ad450886c90c520b842798b67a32e05947738294964f03cc4f0c16503a926860d982d085c3464c8c5864f0d6a284438f86cb0b5216ac2d7868905c20b8c16f821b03aa057c0b2831b04062e4436586b5063616a450a89a116ce2f945e18b79168616d419389e0934326844f28b75064e2cf250acb2905f22d8a4d0c5ab13f6279450a89a10992082c59351938c9e284431482952326465e0b2919581da07528c9c64f0c522844148918b0d6a1b2c2d485af0636080c8c8c073231f01dc0ea50918b5616a412590910bf9463622180aea317193c3148a11230942b619d90ad0681462601b803516c9461e1fb83f317813dd60ec8f74a30b05ac0ea80f301da0a528c1c4e708920efa8c0c01d00ca02ba8bfc247068145f604480d296930ffc5a4517b8f1204e28bac15f221706b40e550a9921a2aac0bb8a58a08305940984fd382723e3429b4f9181b23d1228ec15d0a393df63b680bc964b16a42d78b249ef3008c0574f3788e60f72760c7ef0f113a6e35e86c90b5616b4292852308de0f7264cc0c709152f9e2d485af048a080a5f1cbcb09922f9a5ccc569096a15425bec2e30d292db62d485ad09b20ef25b0c7eb0eb52d262d585ad0a120f7a447c29f21e91f2637a83670ba6082c3e4488d911a223c03e4ac3887a297620183ba9423284438c83510b5216ac2d7864f1586324452e8b9b03aa01dc0af816504062d2459b8b6f043a0be479b8b7c94230d443278a10966b281c1988a3e94c700ec5314a118d9216a42d585af0b5a1ad45618c9114ba2f8c0ea807900ee05942fe820309e20ef45b08a1116da2cd25b0c5a911ce247c47b8b3506622d82508c5a914222f145b485b517dd2db65b48b2f0b52047417c8b61155d2cd65b68b3505f22e62648c06d00de0752633c16702612d865b085b517252f8e52e8fae95872b0c0b5806d03a92d1e07884ac964b090c10145878e4e2a542c34b2397aa2f8c27f8b46958729748754a63820a022c77f4a5d80e603cc0768ac294b7137484248c5906e3d6c1a448bf882e154a45ec7491e7d22ce1af8a4491531b7c39248a786be3e84452cf91071d1ece37390408ebf15f42b68a5c8bc3296c2b98a628b8f10043d940518086014462e43d18ebe14da18ac6150c3a0b3202ac3eb072613241e580538a761fdc413405187a216c40228c6d16462c940238c8b0b8e178418a91230bbe32642e7805500a617d4406882700a2057c0a543d187a20114636910b18f22c8c59280471916) (ReplayFast.packedGroup 6 0x1e843f781ed00260ea22e0c01f021634ac0c48c1902be472a2a4c07507ca1004205840d080e369c6d48dab1b4a05640a685c119dd05362068dab02b2101c6d284011b4e0e4c2058da907ca01d407c802309fe05343f987832416470422d845f0a911706019805500462e0c5c2810b1a56062460c91d7015e31bc21390bc80bb32ac01980550046007c5c18b8500ba33bc0858d2b0b82057c83b90b11f5a062460c8dad239603b48eb80af088648ac2008c6f084e36a46d28da7217b03748f550b182be00ac26390b91b4a13246d590af881a15327d6ccab00ba33bc83b8ed902be170402a80f90046007c00c8fad219e369406b807d1d76102c6d38da922220384213921ea0ef2e0c5c2815902ae36ac6ce921d203f144c9174ed980523b627d6c05d19de057c2e08cab00aa03e400f8b83170a3eb41578da701ae011c8674ed9808e01146d3923f1af5170602e8cef17062e141f2901f1b4e3eb46d283f11b56058c859405d97062e1402e8da708023eb46d285c107e20fbc6d58ed59b52208e0b680f523e517065c28b8300ba369c7d68da5080232ac0a880430066015400f802900561704882882300e2035c3ae87671daa472c07a80e7183236a463791d304c607fc10082f31db13b56011801f003200a45c18b85245e3f148f7833e904700640b68eba8b832e145c1805d1b4e3eb46d28401195600a46d58ed50b6217040ff90af0b7a16c4264840102a2010c0198055004600ac5c18b8521620ebc3f388230eb242f413b80af20ee13e429d50bd98320a5407080d904ae36a48608c6ea163008c21380af183210a485e50af89920544021803300aa007c06b80630fba0ebc84cc071239603d460c84291b51170676a85c119562e145c1805d1b4e3eb46d28151008600cc02a801905ee0bcc88b831b0efe42647a24ed5970a2e0c02e8da71f5a36942008cab02a2010c099803300aa03e4014820305ee0bcc88b87790efe1e0c3d38f4501ae42bc76a831b0b9e177c35b8d7b1f82045409d8137042613f40c680b7247236ba857c0192133035c0b58eba959f008c00f801900522b3a7d6c4010046007c00c8029005642e42e18f1f04060bcc374909d0d9d01766558151008600cc02a80f90046007c00c80290056407c02e8dab0172369420390b90b86478c2638f1f04060bdc374812309e245643bf843d18323d143f4c0e11b5102e627f8151008600cc02a80f9004600a41c984c91d02445c17b82030b620eb43f487e70fe61e0c05c87589d0313fc021805501f2008c3bc877f0fe61e0c7a280b9878e470406b845b017215260c6922280bb407c02e8cab02a2010c019805500522e0c5c2840d1d0236941c990af0e9e42643f982031f5a0bcc2a48ed50b9e41241e550998b620e4c0a88043026600cc02a80290e9e018c3f987dd075a131c8589099043a0d047e05099881a173c84c83caa16304cc0b78fc10bf6087280fc3eb07ce36ac7408da480bb32ac0a880430066015402e8dab081a3a046d28393216242bc03187dd203e16c41d684c70a85407e014901f040542be00f8019215d43ee2218daca17b36a43438db2a1631034021805501f2007c00c84f902761e247a290af81ae05b403e501f85e632ac02e8dab1d0236941c9840d02a203e45c18b851f5a152476a85cf203e412627c8542a03f04ec87d83ca8a930bcc2068023003e00640148549061e17f47e290489f5b0bcc2068b850dd20c6c917915b0bf93a062068029005642e42e1820305e63eb4740405d82a203e4014802b218e1e143bd805d1b4a42e42e184c704060cce17b812280bb431c3c2877b02a2017488b85b105ee080a0a6c15100860154011840b080e36a46d291092386306202ac029044601840a68cef247a367411782371ac636c402a8401081a101c6d38dab1b4a407c655923705ee0ccc10185b100b9407e91e8d9d046e36c41178d63045235ec111802917062e1480f4055a47a367411b8db1045e358c1148d7b044600a45c18b8500aa407e92190b080ab48f46ce82291af6088c014805504393b06742813680bb13241c990c71d820eb202ac02b247a36741178d63046e36c480f90b91b4a32ac1148d7b029a33bc02e85cf0bbe369c8578dab09fe0152857d0af247a367411b8db1045e358c0148223040616f40ff82291af6007c85e8295249705b48e550afa47a407c179831b0dc6157c6d6501fa47a42bc179901ea15f007c00c802900463c7c91e8d9d046e36c41178d63045235ec1118203215e170c279821d247a36741178d63046e36c42e18da50b62131c1148d7b00c2173c2ef8da707260eb43f487f3079613e486b50bd8052095c10c45d98bb2199410d4fad880e00ac5c2816f245e1f847d690bd063e456c924c5c30bf948de1c9806100ba48dc88b84c90b621dfc3f783aca48f173c10e52459af6490e2ee821ca46f13fc030805d222e13243bc877f0f021fcc3f7882b246e14da920c1a52241172631f85c8a47f177c10e523d8446407291dc2191af548e68d78c6ea46f01841118393078e0f2c1d485cf092617f42058da8a46b06249075233880e0ef2918c40107bd48be0b7840d0a9548b60ff864b040548ae0c48c1901da48a622480aea44f202460c454982de10342a4414d829a489a435c01f0032100c7bb4809884e071607680ae829b057c11b8db10446)) (q (ReplayFast.packedGroup 6 0x1f460c80d701ce4424637876d08be476c187cf4f1a550a660b6902283e306340d481b31a5631bc06e808508be43343b880be8283046c6d3805d19de010c0108db103d236a41fb816d021e32ac019805517062e14280845d028210146d28393078e1fcc3fd874f22121e3406e81c39832218c637818d2241050622e85010086015400f8019239601f460c80d701ce44240008c6f0eda06748ef411b80ba33bc02180211b6207a46d483f702da043c02a801f00320ffc8e5807d1832035c073910918de1db4040811b1b5e067423080be82370ffc0b68f5280bb05b402e81c31b4d01760858d2b004236c40f48da907ee05b40878cab0066015407c801f003200ac023805d1b4a10142e091cb00fa306406b8083219a04468678767098e029421383b880bb011c0858d2b07ee00cc02a805d1832062404180e11f0a484202ec10b1a5605b4019805500462e0c5c280ed00ba07348eb818d18de03748668771093d043e0108db1195600a40a7805f02a205640ab8cef1b563674085810f1a56044460c8189010605046d281c31b4e0e4c08d8da903d3102441141c387fe42ca0a0c10d00562e0c5c284050282448c26883bd0dce0cfa0a0c5130a95046e5c18b85085248443b387ed07560ea42d885b5098e358c10191ef0a26150a088ccab02a233bc08681571b3a05646d5805f029e00846d88023003e00a407691cb07fe10142048da71b4a36a41c9805d101204443fa87e7075616c42da8d631b5a080c10081c5089a0c3c13b8b6682230e4c8ea83c9248e35ea02ec45b08ba117c6d78c6f03860342010ccab003e008402e815902210176010801f00ba04462878daa80bb008476c811b1956015407c80190056017409087790efe1e9c3f781110282109c2a48da507e243e41d783a91b4e16c400984011d76171c2fe8d7b0b9e08440c0c15f05310506655811b1db20084015805d1ef2044602a80f901ae03c48ec8da880bb131c2648da51b5a101c22483b8804332ac08d8ed91832008402e81e91b5605641ca80f902421dfc3588055005607c40a08111219e47648d083eb1b5236946d385bf07b612841dd4111a3e636ac0ac80e101b236a4637815f02d604440c08da6872b015407c83e508161fa4867414189f23064010811b01f232ac02e81e91b56056409087790f061adc35881f123e60504677813b0a4a00a491f829982d63f020f8c0f902b204843bf8ed900aa00ac06b91d9234236a46d285bf09560eea0f4ced900aa03e400f8019005610343f08da503d233bc0a8816d00fa035c76a90ce83d3103476c805501f2007c00c816300fa035c0f490cf07ce42cc6d341e9821634ac0418019081a007c0b1807d00be055c6ce88232132039c9178da918de13e42888da707261f9202eccab17062e1402e815102b2055c6778dab1b3a407c891405d9832008408d8cab01f2007c00c802b0242017406b80e101b236a4637840b104601f46d5815f02d606046d3847303e204420c0ccef0ef21e0c01980f9004600a40158b83170a470486389f5031a3f041c980d1019e176415f91071b490446011801f003200ac23983db01a206cc894405d9832008408d80f9195604843bf87690ef21e3c3c18ed900ba358c01980550046007c00c802900562e045c18b85219e0f9414c84271f5a47641f883eb1b5236946d383b907763c7c2dd851722461b3c67781111a5648fc0418d7b014607641348265002a104c21581e90ffe1f5c1ca84b7097204e409d8f590301145e5c18b850d82176c1ef83dd0a2e3afc22d847319de36bc637808121853eb6655811b1832008414c84271db203e402a90cf07ca00ac6d58fad1b4a0ee426c8dac9f5b0f9476ac3ef1da90a6676c80f900aa433c1f281210efe1da40158b83170a02940078083010234ac637810b0226044467786cf053236ac8828da707d23b5214cc0f900aa433c1f28121006600ac8ec89f51b52369c23981f18bb60f72010ced9023601746b18cab0066015407c801f0056131c0f88dab02b213246d28dad080e0ee4213843d1b5203841fa8f450eb21dfc3b2811f014a0be40408d9d004231ba0f8c4c7081a41da0a6c43d0771046e02e8d6319560a64263811b023a3eb460c81891a5636b40858113022233bc0a681f11b5641de0b6854c83e3053402184c700660154014802b17062e1426492191b4a10f41de8da90b6216fc07083f50d9e1d643ce81f124893eb6011801f01da02bc2878dab099236942a4c4491b59143e206924a8933132490c84491b490a6665585490b8233bc0a8805d1ac600cc02a8b83170a1264695811302223eb460c8dad053247cc06b80f51b5241dc6d5854d0a96136c90184d90d9e369428783ef23d6369a83bc0f51b52035c0a880430066015407c83f51e8a1dfc091834385ee0be41a18d9c853332ac02e85490b8233bc7d68c191b5a05440218d630066015407c802902da05ac6d58d9d062e0be4091877f0f420a640f69097002635ec4fa923f1b4d27d61f58e808533015404f80a11e8a46841fa8da51b5210f44fa428f851e187414c4fad82a2358c02a80f90046007c01491cb01da3ac40b5886904c6367412b82f902461dfc3d09097247512662e08cef02a20154011801f031230646d691cb01da3ac40578443245605b40b58263084e36a46d28dab1b3a126417c91170efe) (ReplayFast.packedGroup 6 0x1046d38c6f07f6039c8f94181804632ac05c810b1a5601746d58003099236946d6922b018200846d883f9021e00cc02a802b0eb21d940c0807501da486460c8427241d060665580f9004602e40858d2b00ba36ac00184c91b4a36b4915810f004236c41fc8055018200cc7a2877f023e0bdc3ac8765005248a460c80830146098c0ff8d6305f221446ce4009832a477a001c0c10172042c69580211b6201746d583f9021e32ac019805501f2008c0148b83170a000c2e0818900ea30646d681c523ae48a42138c6f1b4a01047a287590efe1f9c1d78122800702e40af80c1004236c402e8dab07f2043c655805501f2008c00f8019219e04840238041000600243bf8da718de1da43f780e700fa0fec6d29211244e0ea2060c0b900ba36ac65580c1099236946d680d70046057c4359229037d030606b80b9003e00640c080b903e201e40608da70172042c69580211b6201746d583f9021e32ac0118029080636941c9833f1832470c3f984130387070c1e5441380ba36ac05c80c11b4e035c27d8daf070f06bc0e6433f81ae03648468c6f0ef206ac06887f308b611dc1e384fb1b5d07c65c18b851b52038406e8c1923ae31ba060c05d1b5632ac01580c1098e13246d28dad07f6485c24c843d037f1fa460c40c18172042c695810f195603e45c18b850182048484685c11832475c1fe81be8303057c03e40c18efe1fe401580b9018236bc06b805d1b56008c0af91f307fa36a407080dd0b323064637880903561f7c22d83868183146c0f840b9804236c402e8dab07f2043c655805501f200ac6778043017203046d284c9219e060427c84fd09fe36bc6d381f183e20ff46d480e101ba306463782bd890606cc3ef418187f20502060c0b919de00846d8805d1b560fe40878cab0182010c019805501f200ac27c84fd09fe36bc6d383fb07b607c422d846f0eba433c6d4880b0a5a4864213849a8183008c0608c1901da0af2060c0c1017233bc0108db100ba36ac0878cab1b4e0fec1fc803300aa03e40158141098e48641de85b1030236a421e8dac8303010c07090a6828304847c3853a818302e46778043004236c402e8dab07f2043c655805501f2008c01580c10282431c3c287830ef604846d69229183244246d48403087a48620a0ccab004236c4087805d1b5633bc02180b901820fe401980550052070c0a08c19030231bc19f8da908be03741e683438ff6018a19fc0230531060601480211b62070c05c8cef00ba36ac1fc810f195603e419f8d7b1f8206041948da3067206c417b87df023e116c3bc87f307990cfe677802904320b0c6d18325203a36720a0c029004236c40e180b919de01746d5810f19560cfc10c814101c203646d48c6f10d60b0c0b58da3064a36720a0c04301820fe4019805501f2008c866874f219e1d9c3f98783098e0f344318dad08b606340a09222867f02e46778043004236c402e8dab07f2043c655803300aa03e47e0818110d60ce46d482f701c23f220e1c5cf0ba2486a0a0c081014a109c2ae40c187f200cc02a80f9005601d406b80ed01ce43348678c1918de1d9c90c8081084e029205cccef008600846d8805d1b560fe40878cab0066015401481411b4e13fc05c8da50386035c07680e701ea43343a78c1918de36a43b887f308be03041e6829b0ba248ea05cc05d1b5600846d883f9021e32ac019839301723a046b18343222d070e0108db100ba36ac1fc810f1956015401581c31b52100c6d6843d24320eec29d85b10bf220a214cc441015d070e0108db100ba36ac0878cab0046070c14c8c19057b48a46d64299804236c402e8dab02d6367403c804307f2043c655803300aa03e4014802b17062e1407091091e8a36b43c18827027614ec0c0832524323bb410c8da3086e111c15e86308387010c1fc8055004636b49148c19067e44220a0ccef004236c402e8dab07f2043c65580550046050403a807907fa0fec6d48da5099248840e184fd1b5e0a6402e8dab1956132402180211b620fe4087803300aa00a47a287590efe1f9c88b83af875e0bdc2d885b50406358a0e1c04300662e0c5c284131b5e166429b83d11042038406e87830385104e021803305321d3c19fc78310c60c3e0c681cc85332e0c5c280e101ba306463781b3224105066778043004236c402e8dab07f2043c655803300aa008c00f80190052050427c82991b5e427c37e821d061e1e2c3c4878d0f9e3d1441580d700fa05ac0c08d9d218a047429d430f821e32ac19f88628533050427c8cef004236c402e8dab07f2043c65580f900460e5409c878d105614ec2648da51b5a48ac187414199de0a640a08395831a073a19fc18d00ba36ac08780f9003e006427e8193033a067c09d8d2b18de368c0738fe90586060403e429980560f6c02180211b6201746d583f9021e32ac019805500461e243c68f451056035c0f88daf09fa0a646d4847318de036460c90fb015d0a661fc85990a7907c61ed846f236a06fe6d480dd18dd050601583db08b633bc02180211b6201746d583f9021e32ac019805501f200a409c813709fa36bc23791b51b5231bc06e874f0eda476c0618d2b053608646bd83291b4606fc6d9411b81e2463202ec10f004236c4655803300aa007c00c816d03d236a41fb805d19de010c08d8da7028236bc0f882992396)))) (q (q (q (ReplayFast.packedGroup 6 0x496631782928f5b08343d68788a4af160c7325255819a1232929c1db0435494607e811ea0f741ec09b521982f648627d2c02b005a3e92927c25f04ba00ba74ec70705da3e8437b8e9c86970d8412a834aa49b3c0c227524986be40ca922c65f1709490e2aa923f8c220d2a1dec3bd08a148f6011812ca477069c0e55239821e061a099c1330a5148de2f687b2a3730bc48dc522f880a0ee2915d0331495489e25984170aa946e612c91b8a0cb1b9c8325223883611527f9c6e71fe5488637e8f94a43f428c75743118b4e0c42136c0a10c7a09b290ec07700e20b9290dc24705c910961cc8424a43312cc2c184170aad483e50b83311495480e03987b8995b32b46968189183547ee21c844b0c610c461058310a3d710542aa51e7a3ca02ba8f1c0ef0165477e1cc83b8a3bb32cc69981891841476650c833114990f5e02783d7005d026604c808b08a9475e14a91fd20a5475638284b310b9474e3018554a39f190c331841b1f46121c85e88b508a53cce3388f32a3870dbc2c2872c9fdb106c3218fa3217a11527d3cfa7096a15f47f6887ea383191434a51358d6244d2805c259201505260818148a37f1bc47318e951dfa182c752497d921a29e4050897ca15b42b418c51b983ea079a8dac641109e46be358871ea35b0cc41af8dd0a34f09547d58f551d49468e387886d1d2a0d943788ea50c163be282bc86d0c16415a8d0c2570c8a18c28c6c58502f61cbc396860b0c121a94753518788020f6a77ccef91df944de17591369b7716346dd41e987f607a20a0c159028145f61f391ea8227054c0895151845646e289ec56b22791ec61f687b0873f013c1cf442d882a10b2855c6f121550eb61f583ac9b4b0fd46d24d7b87f235ea167c18f059d002606e8008a26702148ee475f836a073a2f0c75f0bc1422e06c908aa25301bc89450438206410a880c6e72265426612591009e8f18747a346a38c0e1a8a7abc5691ead3ae636c8eb89a470bb484c46678cce348a3f0c04b0fc145360ab91be8033037400c512581ba477a88bc3fb23cd44460aa91c0a20f03748e951058352073287dc0e9234540ee06c903aa1f30fac87c50f782aa445a107c22b041d431e117912486fb15e41be4f77848a3dda760c4011d81369e1228da6887f102c21f4471880211c224cc41f09312b3e0938acea18b101c8f150c3847e48fa84bc225212d06f60de91aea1130ff4844509584824252431c15110c5218637d8860909f19844274839807620e27becf7d0f7d42f604491cea127059484940518082014245ac3fb116942de072917c96db10145b650b58df243da80ac6e7202942ce32691509ff70fec7fd446987fa11a2775c1db1dd53ba61fd8ee89daf00f476b50b18ce2033416850ab86ea4534779509984a20dd41a34d238df2348a3ffc2f30ffd415616f9054a0eb3d6c43c8710a0af3a541a3504782ee154a80fc35120ad3fa6257854e9faf16042a94fc98c06154a7e0c36502ee45341a548b9896a3a9a3e2c5ff0c0a3b7a29cc4430d2914d612081fe875b05541c984ff075a22e429d431190ba1f14195416782ce04c418891f080bf14d402f85389f5b0fd4071874e904f03c4059480d901a209a7c3c3fd08de0f827bbc4072491135e26b84eb0d9d3d6602181550eb93b660ff9047040107be11585b503b207ba04ac0e901a6469c04a4ed58b1a1482760c5df07b93a8611f85dd0bf93a06230819d018539e60758477037a3f5a6d8c6630d26186c2454dab8ce21222154c4070551369e2e182029b4b1664230849a9af708dc677c15b0eb92e163228692970339ac24d4b678c4a18bc24749f581ea0752454c765018121ae078844320e9214630a8625052120a607a8fae904703ac069482184923a8204bc099012e18c2405c6e5030111c62eb847107b90a66078829890133c3410e47ff85e200ba3fcc02d04011fbe0ed90aa8fd3198c20d87e78c8618c23f2c639082a10aa3f0c15f1eed191e17882f31e2917e615880e91cdd176e0b281ca859f476c07f8ec0858f0b3c31282c68bb3191c45445c1910e1cba209c413089d16fe0fb81e68a9316b42d483bc8a2f039c7eb450f81da12de0458eb0893302a412d809a882719447588450875f03ec8c3433f87de0e4c22e91fa83e3054485a41e99d7e3fea0e1c12d22b604aa0dfc51b0291060631f85ca82270cdc8d68136821f044c85b40c181020302084c6491cf1000e8c880028183036405240b984ee18c202ec1d90419015622280ae804313e42a5401f87fe01f200cc08523bd000e0018109020e007c0158b83170a059400c8da9004247cc8e58c1900aa0fdc1f783f507d236c46d28dab1b4e1f8488286ce80ab0414695810319de039c637818f010600c406b804300aa01746d391df0ee236b43ae81551dc236aa02ec1051a56040c677818f0062010c02a80f9005601746d581550e9e1db43c1849f0272116c27c83da80bb3b846d6402180ea27840014019800605940818cef01f2007c00c802903d203d44358dab00fa36940aa83e508160ff46d88da709fe0e4c0e6818d23821e243fb81c28007015407c8023003e00646558033004236c4087805d1b560fe405c810b1a5603040af80031b5203d4435807d1b4a0ff42648da7008e47ac86784270312487a001c0b902be01746d58cab000613246d28181008e) (ReplayFast.packedGroup 6 0x12cc31a83a70e0616942dc8e691d7220cc41888491002184c3f88eb7085e10ac32984cf04620fdc07081590bed0cb637186e915622b64259861114e6248c0bb83650aaa20dc7ad922a82671adc35887d70faa21343e385d5065a0f0c099525d86ea28fa81ec37514892ba61b28a2295cf0e9c72046078de2181a562c5811e5221fc782925d124514162b78504955f0bb481e4a6f946e469c52c495d896625724eac5911d6925762b5915692b71b9c5238ae70dce1b44537895d15d21bc44ad495d8dce2b9c3688a6f0dd22abc48f835f05da41647fb8e7d10da05cc5628e9512ba3ea493789d4a00b41743439004a287417497292c325b13d7690e8f5c914b404416b88a495cf1b9c3718ae696c319642c087288bef2d842fb45b99cd2450c2dc4fef87fe0f7a421c83d10763c147318f0f0d4a1cb217ec8431e020bf43978f090d3617fc7f7520988164822216c63d014210b298bcf2f24993e9e20b86591f4d4c56320871c8b971b942e5470d8ada1c32989c2e90dba2172988c55f089d4c3e34986970c821d2a986c23b03c20ab410c4f75844a3dd2876c7870f5643b2985c08101794c266e38caf099236f2983c1651d85405e0ac80fd202d4c163bf8122a6071d2c34853018836128422747938b3237523b1c7051faa12d43b1417d8cf2479200ac0150f2605f27a0c4a10cc63d02926c4b50af63b4a45fc1770ad622fa880c6410ab242cc7b38fcd02120edc880868703f213049264e8383620b2a550c63f154217ec74152ff89de12fc1dd4f559eaa3e8297ec4b51d3d46361bc918ca56b1b2c95a43ab87e60eaa6d2c0dd1b493a0606e8e8080130214004513381b644ca894c06722514a3631f928c8b731b642dc52918df64a42944c6432511414638490509d6f1b6475b51b58e9246d297dc6430d214be62fd8fcc9e77185479d52f78d6222f297ac40f07861644979c4a1090d4bc61228316a5df01c42564e97819a3a5a93fc6410cca1c2417090cb05be095c1a8927e9f1f03ec7c752ed84aa0d1a7fbcff70e214b6637e92d8a5d7096410c52e9872e0eea4d0c1b513414b9e33184889d1715dc745528d8cbe4a328a7c693089e17b48a7504b8cc6412a7e9c1551fa54b8e37484ed09e20ed49714da783b6369a972c58d22a544c60fe91312029181e17687070ada12cc30352cd8e124b3276ac4731da91abe96b85810d5d4b8e094807ca03f193c80f518d905e39d48c652e184ae199416f82c8a5bf3d6c44387d91e1212d42be87310c12155a80bd01702453c3e2b68f0ea06705dc81952dda2b60f6406686471d2d4b6e0bb91ea8b3715dc2cd52d987b214a296bc6590b021cc24adc2ed06ea256a96ac2570595402680487d8a5a709bc13f8630a5a33fec2f352cf8d9a079a77cc7c51df14b3633890508bc7197c37e85fb0bc54b2e38a83469543197c55047618b4a1d847d5520b87a60e821a1c34324154a7e12890aaa15f160494f416382c642ba822c87310da217c7979044a587050c8575237858e08fc7f14aa18c7e4b0a303cf5f15422204303885e8ba748dc2e952c9847e087a963c097030d2a86382872911022a8443f51cf8942473a962c08b03893b7e1bb865b04aa3b7a961c5fb0d21497e20b925ea583189414a52bf8c8a0a4a95ec3b307414aee3228294a57321dc81c50fb847643ea95bc0e701a14ad635a85a91dae0c62959c6df0b9529b637d86ce92a33a1405f426b8c8209aa1b7c95106de29b2958c3030d9d40fe33087468d57093c16b903e88231dcc05e415d8cb21044355414982ba052249ac36d12694abe360874690a7169c32b820b10a54ab63208724a55717ec82e52a9819a0b1a7e8c6e31fa14a9e3a58e1ca54b091c80e52a399c239642648e42a54303b487551d784ae191416f91d6a53f1cb47489146a53b379438c8de2a28f1604732507586da196c77e88870eaa3a22550c85f1e0a411254bc66309421a4a351c7030d45256e3e291a2928703347d149358cb63bf21b7c95106de24d2357ce911da51a8e30786af10be3d6c44091468c1f183c35145899286256c2c48585152d256e56985831541219683a886492a30d941b1895a9287256c4a8858112854a6e70c8e090992330a94cc08101b2029a8d0c66523414a5e202854c8987148c29084c307b94a5611d82e4a49f148c29086c50d921314261804f249d4a4e2b3887ca523163c3a1528f9c4232040ce8d04815712840554fed89423fb2946c5fb0d25493e9278630a447190c25092229e6b19842c884a11e694a2e7b1904ca513128420d8452a50f100c1e0482d8ad620b4939507b81f6054483d528586fe4a0e2c891c6a473025c91c5281a13643aa93fd11305291e5e7d7816d00ea15320e8c8370f2e074293ec3dd0a4149ee0b681d2a0a3193c1709050a4df1bec337926ea4f3163c3a352778b2242d2937c58f24dd49d637d851ea4e715ac73252718cde49be1bf87469d7312cc75c526d80ca00ba935c5a70caa105c3094e839d06172a934c5fb0f6502ae20d86630c86121c7d188b508a602a405580cea4cf093c16b826c9de33bc47d54e9f8e020d7c17686f71d3d39f617686d5096239f2932c64908a50eae2da83aaa4c7290c1b389d0a4c30fdc3ae4f559eaa3f7292fc65d0c2539f637b8e7ca4bb05dc91352439d2a3cbc25981772485496e74a8f2f1ccd)) (q (ReplayFast.packedGroup 6 0x291417686f11de61a8c7ad86d310f2221c56e8e7725562b042be8ad0900f2b94389886d1cc6156c77e47d18fa2201c3508e8c900f3bf434d87d08fcb3ea452247998fb2246c5688a6b02ee492452247639f42291232aca6b06ca19523b0cf09110a20dc7ad874d86ca05e2386c5eb0bca0e748c346f5916629aa153c3711f52082c7cd82a68dd305dc48d46e7848a0802371d1e50159074620a81d08b7316e437d81328d6702ac18f831b04864072353c24f05ae214a32ac845148907460e885528c6b1d2487146078caa3bda2eac4171fad16e62b38583238e2a7a2cec567228a04ca2c5c08b005d15fe80785528ab71bc45224539a09a154c55684150ab22a0228bc6ad0d3e182c2ff92ca8a0b1ab4352869f06ca1f1477c90570e1d140e572852d1595128e2518c9889cb2a547c1416781560c640b3831e899f106c97944cb808a3dd2258c17b209e1ab42a8449d8c8a415223ec1dd04c1119e31986a688571894321808d015a14e220cc68f0d2203dc25640e981d20ad494a43a5834a145a19ec65906790d167979006865b49cc177ce9116c104061e984868177196432d89b48157040419680bb01560e94739895b068a3eac4368f2f05de25521a2c0bb020202ac196895b1f5621b479783a505de398c20c85770ae62a6c1a28ab8883302ec4ad80ab02020cb41d28fab10da3cbc1778e631ebe28fa177c17705dd0e9e1b58844874b040405d80ab0dd2296451186f10e1a299a1a2c0ab0dd21adc2c6914324ba3c4c56b432d8dd2040405588fd0da2243448a860711ed0bbe2b68f0083830db482d40ab81761ba40558ab312b618cc89580ab03822a1c32186e915660404371886d1e5e0bbc1d18adb24e62a94250841b26210bbe05586d10dd22acc08080bb10ea21244ad86330b6e17b44368f2f03822a1c371874b1e822a949398ada83831ba40558ab312b6040405d86d105de2b6a0d0c9ad06ea26f2080c10114d505e6397872d0c1613920b1c62f08fa0b42080c0bb0156256c31986d115ca468c52240ab81561ba4555839501760404055816312aa28fc937835f1cfa2ae20b1c0bb020202ac4ad8a3f234e273a080ca6701570404055895b017618cc37486d114b22574535410181561ba405d895b0c661c042d286d10e1e21d443681351e5e3a549268e670202271c553926f1291040636886b1020249cc2b389d324e2256209ac25524bd02ae0bc8163026a1ba405d895b0dce1b440e0895912920bbc49e80ab0b160682177cfab10e61fc443a880109660e9c7e787e50b32132a0e0c1630176256c37481c114de271a0e0c6e90176256c35881791f5621b4439928306ba16440b186d10d6e12cc0e0924305de450c19689cb1d3e26b2196d1a714763d5c52242ef8e020bbc4d68aaf13b10bbe8d388f6838312cc37480bb12b61ac40bc8fab10e61fc443a884d0b224a0c0b186d10d6e26f45358a231eae297c8a18a710cae1bd410585d5078649d4294852b0382132c7d183a7149d05e60b180bb12b6271452a91a71461058e09a86e901761ac40bc8163153e25149378f571525058e35886e9026a05e425980bb0e02256c36886b7250a24bc49c82ed0ec23a7c37a894d12be162c8a992d902c641720d0cf57129905e64a49285151104d605d895b026a3eac92d886c826b1ba452c8135031a02ec37386e90d6a1acc0bc8a6b14aa15bc2c58fcf149e1fa405582c11f4505e69068a54826b05e40d084b3026602ec09a895a834305e405d8a6b1eae297a0bcc1330dd202ec4ad8aa7096a296409ac17b1de21542099c56f0afe2b02080cfb71cc902ee3718ad902660634258832d15de1ba4558895b0dce0404571856f01763ae454281351546162c0554135a4e63cbc41d9148817704cc3718ad9065a2bbc571856f031a12c44ed842b0dd22ac44ad86e70d6e14ac09a80bb154504d6558858b015649d4542855b116a2b9a055c0ab239d02ee2b786b70d6202ec9398833106e20143cc8466820304cc37184b113b610ac3748ab1118623044ad86d11592292c57181350dee15fc25987050b4a14b42828eb91032207c40d8f05102221743cc883f24ae413442c834502020bbc0d0859d02f210641d2874d016e201c24e41338dc629cc371896114961b8c56c82ed0e0e1b8c1968aef15c61ba4558895b0b4a1b442678ac90b1e1b8c368895b0b4a1ba4558832d15de2b8c38382ed099e2b2425889db08561adc28192731546450c57586570dea082c0998fa88a071b8c21588371eb640cc49144cf89661bdc42f883123aa206425986610ad214b43b1927310b2140c54292f5154512c621586e3065a2bbc3748ab1072a2584937837f1592150c571852d0abe38d2215c6e3065a2bbc33086e915621ac41ae874715c610ac1b48a4a885725842c8858f15b22b24551852d10590cb6371832d14e50d16258842a865b1b8c52586e3065a276c3748ab112b61b4478d82ed0de2169443f91d515b10cb637186e9156229cc1968ad915460d94562432d865a1b8c53986e91562256c2d286d109422b641a289610b0a05ec945882e868b12cc20d80cd1e662b8c6d585670b1a0f0c56486ef0a5a140c40c881b1e0a4754440904d10b20d143048730885714b4265432d865a1b8c2678ad8865b1b8c542895b0dd22ac419688c311821b442158ad8899f15b4571442b882a) (ReplayFast.packedGroup 6 0x257c40849d38c3e185c34849458c3e18a41648959177923664a2895f13be16a44eb86330da626fc1768ff911b205dc4e8495f85c225142d585af13ba29d44ce88a705a6257c4c8d1910439257e30f86290592257616581b10709256e0d881ce92b316ac2d7823f043916ce9408b91173a16cc35a82e12502187c31486cb070a0e0c8ec8319256a22dc74145b38b662cec0d683848b6725649408b910c521b2c2d486170b5616bc35a832716e20874756823f1d9a0c645b18bad12de284c50d89f30b663d524acd28106622e424a2c5ab0b5e0a6c1108383128a2dca4a6d21d1dcd25165768a4d0416277249ac5a90b5a2b0a1f9c3f307f22f0a48dc5ab0b5e45e2461c0f521d5005e00b8eb09183092c37a48bb84921a8a45bc5a90b5e1ed2459c6270b52185c2d68be508aa0eea444c5a90b56092c444488ba2b20eea444c4070bf921ce5f18b3690bf16bc2d6806d24d9217610083090529214e11f821a909b01d403986a2907f1fcc1e34835874613ca417c441077520b62d585ad0a220f7a3eac4e10fa9207e0af81ca902317b430b861f2605201e5b78b8d04ce2c1a401cb6f17360be459b47e5847e3c2a3edc6bd0d921b2c36186b5035a069c7e347d5880a15223e8c56915a91eee2d485af04f61ed612082008f332da42da8bc48ec7189c36485a90c2e16b435a8403080a115427883be8eaf116c06a47078216461237ac40b0d451ba620488348dbf1ed43dd46d99c9e324c22f8e4a8cd3323c2318e468cab3954726845f192d182e7a58a708c0f310c6a9818919b1180601e91f88b4f0ffc444851100560f6a2d2c6f106d63e7a2cec04b009e14a22c2c0af016619148f2455b88c240ea00fc04f003d155e0509009202114e61b2913685573ba429042a58556182c15242a78cae0a9a28bc65b0fa110be2fd92b286c70ff41ef413382662b421a4c6f30c0d04ce1a4855702650d262178a6b123605dc28b8ae30f323c2429c92ad0dc24134556413394d6246c0bb813315ca1e647848349155a12cc2aa86110c123f021a4c13315ca160454f858512b2159c2178a6b123605dc1b283631582145c57187090f323c2445d88b721662a0496d86ad06923d6c443855b1e2624d457092dd13a5156e535891b02662b941b281770f323c24217851715c642cc54092db0d5a0d247ad888706c62b0425e86e10b022a7c2b387090b3910be535891b02ee04cc572836506c62b042d28ae10dfa10bc50690710faa3d6c3e388870aae4b5c54f83d90cd217ac1048f9f148910be2d28ae102662b9428b8ae306a226442ad8363158229ac0998ae506ca246c0bb90111eb6221c96b8a9f20ba0f64055851715c61904217871d0d0e19548e189350ace256492a89d2885f0d8c56092ab15ba18dc33483d90dfa16ac535891b02ee04cc572851715c61c243cc88031e1222ec45b85390ace16148ae8959150215742478415014212f434c87ff085e191c1d183a08b4b29ac48d813315ca145c57186530dda16941a8899104a23f022d2ca0d02662b945358365123605dc3ed90708b3b160c7898ae08b0716ac37e83d90cd24b6436785eb2246222a2abc1330ab62b92247c4230192123a1b1c13315ca1e647848a6b12360d942be86ef096a05dc2ab92df247d0c460bb90128267145c57186410a2e2b8c3a4851715c60d8c4c882e10db21c2453587070f323c2480f8a0d05d604cc3068415082e2a0454f8f67223e2ab44e984b3238a1f5442f86eb13aa3ad44ac856702f61542099c51715c61e647848a6b02662a7c2ce8ac110c2160a099ca6b06c6264428b8ae3203e283417586d90e0e3e2c56084b50dea04cc4ac859113aa291443e90e30dd60cc4570831113a504ce56084b50f323c24535817b0266155a2c1c95902f648642c18aad0a721b8438e459d8f323c2453584b50af61ba42ab436394d61b6428b8ae306c6183420a841715022a7c2ce8f671f162ab456084b31d3a29122cec5170e922b8a1b1c6d90a2e2b8c3a4836312b229ac128851715c61f942d285a70c02291456e8ae11f421b7c3ab8aa086c729ac128851715c605ec1b187490b3a29ac2d386a915c24a4c753459d8a2e2b8c3cc8f0914d61d243f2895902f616743b1855704d612cc3708aac8fcb145c571874914d621845608a45096a3a723b1c51715c61d243cc8f0914d605ec2ce85388db31e647848a6b0d3e1b6440f8a808db31a7c28b8ae30f323c245358763155a1b7436c8a0d15ba246c0bb9227209a2a7c2aa86110c121f944c8835122711f9628b8ae30e9219b42b38a6b0e8a3e2c43e813315c22564522837f13a60b5c15347638a2e2b8c2dcc7491ecd145e40889590a2e16e45408a6b0ec61c44403886d15823a543f2476394d61b5c36a86d3141a2ab456e8e7b1322215c4368e950ec5204653587991e1205ec7338f5b10f21c44389869f23a51c5638a834c8b7318e420a87991e1229ac408895902f6154c2aa85b90d3e1ab41ae8ff8902320b44084807896a201a416ca6b0f323c2434f881fa5b6246a408c63914d61c3c4368e9510221ab425a8ac10b1e1bec937903f13a60d7497648118c7229ac387886d1d2a201c56087e5a4de1f944e9480794d61bd45638a448d4716ac2d485fc8a2f29ac28b86050bfe2b948558a448a2f2b94535903d15ca29ac403860b0ca6145c32c8ae1153e))) (q (q (ReplayFast.packedGroup 6 0x2f0401d806d1726055c7a2804516ea01b45c985a902c20c845b282f91121058608b86cb0b561ad4756831c80770f941fa83e90f962f0a003c06d1726055c08b80330d961ad40db803b169a03f400382f7063a047c3d3877f170e058458b804101b63d1407a81d502da057c4ad416180da045c36586b5000e0c743d38b8717260e2415c400780da2e4c0ab8007012306ec4a28b74800f05845b2803b169a03f40368b9302ae024408f877f0ed22e1c0038af904ce02da003c007104e110c5e24007970e05845b2803b169a03f40368b9302ae024408f877f0f421dec0db85ab04c607cc84b90c716ea001c472820f12b22f22107c06d1726055c01985ef0f361d620b0c03b169a03f40368b9302ae024408f877f0ed2045c2d485af0f4e08145c38263016e2be41438ba0816f020c06f80a2812300ec5a6806d172606dc0ab811700661af436486cb0d8616a42d585af0b5a1ad417c8b65174200f43d3820317ce333c1028321050e2e1c03d8bc904c62dd457c80df008a28443b3875d219a0fcc5df8f371f8d00ee0368b930b5216bc07a803b05ee0be45b2918f040500ee03681170d961ad401d831d016e2e4c048805711b502465b28af90c52185c5c3829304ce232201dc0b715f2083c0368b9302ae024458b8161034e2ecc46c803a82c3024458b806d022e1e9c5c9830f167a0b2483d832502c22eca187c0f5103d0b260ce8f4f178d024603681170f4e00f45c98157009239e404881a50e0e3bfc5e38b3d01f2083408f8f8f0ef2067c3c18bb302c204ea107c06d1726055c06f80d9170e2c5c0dd81a516ea0ad48b241b7846e08cc5e4868b170d058601e861f0c5216ac7568b75064e2cf4025870705960e02036c8c300d902de4358bc480df01bc0db814680db43ac9528b8712362dd40368bb30c3e18a416480b7015a1d9435e862700ea03b40738af9162e083c04080a303122d340e781a303522cf45e3874709160ca44af8a4c80db045c0b0806d00ca03b407387db039d05860b5891b16ea4a945c38227015a01140b080332476072c5a681ad03622cf458b8151206e44ca107c5a90b5e098c13383cf16c902b65e080e301ba03845c38b1715f202b45d0416187ca24ea05bc91b0f0a00cc5ba804502c22cf40a8882d13221d6405b839f178102de1078b7502c22cf40a8882d006601143c289910eb2035c07d830f0536035c3c287f508120ff42058bc3177e2f2488884ff0ba2063405b83cd0eae2c5a107cb7502c22cf40a8882d006601143c289910eb2035c1cf820f17810e7e07192a5170d083e3c2816113222cf45ba87a90fea0c3c20483fd08162f0c5df8bc909fe083c2e8801307950c3e0b08b3d0f0a03ec35e86cb0d8616ac35a830f17863a6c1cf8bbf22220634757430f82c22cf43c2816f004205bc187886293232cf42d585ad07ca24ec4608bc907da2efc1ee83df08de11cc27c8bc7162e0674431495b87ca1af436586c30b561ad45e183eb1d36264249dc5a90b56256a0b0d20312762ecc0b0910a92b747a45ef493b86ba187c30b895b1186265c49d8692932f06bc0e7495b82c245fa49dcbc717661af430f8bcb16ea189c36486290b5216ac34391e90d122f04200840d170e0b245df84870a3e2f0c14e84fb08ba270a416c22704562e1c49d8bc8841b13e42d585ad09fa14045e18fef177d0766022822b0eb100ee58b818d00764c2c85d811e80af2cb44a28b750d9616ac35a832f00ae1e9c1058b65063a0be447241bb80ae03cc0dd8327167a057c0e581ad03562ecc46c8b16837706ec7738b65065e1b2c35a8165165a0c7417c89e4837708a402285a90b5e42541ea8af905ee0cdc3e68bcb00621a243468bc117be03847a2405780ae056c8b08bc280af015c106882d045206ec0228b65231207647f2420d841a0c9c59e8103136920b65e586890d1a2f7a1f9c3e507e60fb43e5c82d177d083619787a7041a0c8c5d98327167a1eee07991748f4f1b2c35a87bb06360f52106cb2d02ae08a45b281d905f208343d387cb066d24ee3448bca80af08a406b899716ca07643cd8b8700ae1e9c49d820d167a0c8c0af910b17651e6e06d8389162e0ae64ad8bb280af1f2c4cb8b6500ae08a415c8b1701b22be43cd9171004626d419b82f705f245b459649b5864e0c8c59e8bb302be06b40a3479b85022e8215cc79b132e2d9415c826305c2425c17b835717410ae63e5805704520ae45d98323066e2e8417b8352857306c415c8f5c932f06ec5c380db01be2c5c57c8ba1050e42f20ddc7bb174102b604480ac807702740dd81a7007526461cf8bbe807703e45a680fd01fe2cb459e803b00963f0a49dc229064e08320ddc61f0c5206ec1688945059906ee58b8bb311b2020406c818d12761dc43d580110b5616bc1108b7503762cf407f80fb06522d34596820d045208945c9883916c906ee58b8bb311b203e404e804b03762d347e180fd00762cb20ddcbb30d7a187c0dd874703420e124afc8d90b5616b41ee8bbf08c626941ba89b491b316ac2d7829b0546236249dc5ab0b5e02f48f0829b11b308845ba48118db61b5c4cb45b38c3e18a4024804d05a10da61b4835f12750e1653a838506be29321c2ca4d11b216cc4af8811070925162d585af04760872408c2df06b10e1630f862911b220444a283851d0616ac2d789909023) (ReplayFast.packedGroup 6 0x217c233c06703a90ed605a803f0096057c1da81b708ce189c49a861f057212245b686bd0b5216b483f818d0fb606bc3a3838503aa01d41dd8be5084e0d6413185870312422c0678b328b0f2bfc57e8b050b32161a233c2b916da1af4364851f132e14921dacb2903122bd215cc935007e187c31386c90d9616a42d5804f1dd23aa445a8fc30916139c28d8114841b2bcc06c8031000a06dc49a8b5116da2d5402080b5007e1af430f86270d921b2c36186b509122d3c22f820d057214947e38f8916710ae65a78627000a24d430f8489007e012c7e182b9028a073a15cc005126a2d445b68b5505722d6c0d78594857313ec2cc8a8c841b2d3c49a8b5116da2d541fa86bd0d9216a42d585ad09ce0efc9198b79084e2d742928b3902aa13fc547820d152106de03890e50c4e16a430b85ad0776115407a8faf0d92152435a84f10c2e189c2d485ad077600f422a4071807e1b242d485ad00f201dc033807102da15241da83ba80bf02d4002861f0c4e16a42d585ad01da026402f8ee907f63aa424583bb0b1a2d24224858b0399017e00284670072017c00280ed0b5216b40db844921aa0eea0dbc0ed1f5e189c04c861f016a122415c80ed036e07542c5c03f0d9201e403b80670a920ed697186c90d6a0ed4278816523e604aa0dbc5a90b5a0eec03d840716ae06dc35e86c90b1605dc0ba8525035e24ca2c5cbe1036e05dc0ba8a53126613fc0d78b44836f2fbc2d585af036e2a6202fc00501320ae42d485ad0eae1e6c3ea918316ae162c2138bd317b200142d485ad077e131c0cb80190ee220945f084fb0b32017a2c5c6c90d7a147c3bb8bcf17a2162c7358da48eef2f640cb80190eee203c6d28be08f3700143ab809901da1e6c7d786b50d9216a42d684f1077e109c5f08b57032e2f4c5ec8da51cd600623cdc0050ec703b4767475781da3b3c5f5458b81ba127c8ed818d02922d1215cc5a90b5a162c15c809908922f622c5c5ab08b63ba422f846788ce11245e944678b5216b415cc3bb00f2465204cc5a90b5a100c4174039816a001430f86270b5602647a7858b01160a642458ee908ce1af42c580390d9216ac002861f0c4e02d4045829909163ba429482b90eae2fac5e9850116891d5e30f8627016a122c35e8b2f17d62f645a2819d10c624fc3c481a70ee61d1c5dc8a531d020ddc1c2458b800a189c36485a90c2e16b435a858b0ec615241dd84f110521152383c3850d7a1b242d58ee90a522a542f7ca8b0b0d162e05a80050c3e189c2d5893509163ba41e78467819e0fce5ed845f17a90f3e0028b6d0b563ba436486bd0a3e0b241b18a92873f1b4c233436396460d8c27d84fd167d0d8e5e8850116850b260af9068857316a42d6808b0892409c91440398096042c01c420f8d9216a42d686b5080e222c919420d8be23dc20f6c7190abd06ee38c85608133001404c81ed041a04140dd84e70c4e16a430b85ad02ca06a410783bb1d661152107c1650352408a106c1050376139c5f541ed820a06ec2738beb03b305940d48f648133001401e85670c4e04140dd84e7016a187c2d5848b1dd2033c04c41bb8a9201e409640998faa1b242b386bd0b563ba428f8105007e16a430b85af0b5a2f845e984fb152222bc77f8099077601ec2038bef036f174410e8b7a82c3068c0e640cf88c2118c5e740a3a04a028a05bd05f02fd02b607f813881230ca4450406d88861592002c005165a00f45e586270c2e01b45e2856108a600148cb8b2c80df48f4758406d978a1c645d040578886209a01ec16513e900ee2d585ad06c50046221855c800f06ac902400580222e1c0368b930076001457c80ed00222e1c0368b9302ae16ac2d781cf031a069c0d681b1036a2d3459e8b17178e03f410681390f1207543b98077043a44cc5ba4005800e00140c48b4d007a069c0e7403d80da00445c38b9300770e245d9401180da2e4c0ab8090800f01b45c98117046608bc5c387a716c90016003806d1726055c0028b3d01f600ec57c803d023e02b4008403d80da2e4c2d485af05ee0be45b28ba1050e081201dc005167a03ec0038bc100da2e4c0ab81170c3e185c0708011023e0bdc17c8b650f4e2f9c349401181f6010c5e0806d1726055c01985ab0b5a1de43bf87831e8a0f945ef83e9177e0f7c27c813b064e25645ba4005800e2f040368b9302ae045c019804b007605843e6877f019e001458b80410eb21e7401e8b6505f2453408f8b4d01f200440f6803915f2099c5c38057066d00e62d785ad0072162a01ec0071782033c019803b00da2e4c0ab8005162e01043ac876502c21dfc02581170c3e16a430b85af0b5a00f43d3806f05ee047c07c800b01fa00bc5a6808b15f2028c13186e70d2501be03681170f4e2e1c0208b9302ae00cc2d485af064208145ba8263111d00160038bc1019e05843bf803b009601b45c98157006616a42d7806f170e00145b2803d0e0e2d3407e811f05ee0c845f3820517422dd45e48263050e076457c8765016d00160b0877f00de2e1c0038bc1019e00ec025806d1726055c01982f9229a047c5a6800500221c1c3ac80390f3a2be413381ec80df012c0368b9302ae045c3d38b6505f2453408f8b4d01f201bc38340cf80da2e4c0ab80d701c603740708b87162e2be40dd808903562dd415a80ce82c3001c0568033000e)) (q (ReplayFast.packedGroup 6 0xdac1b4438782be0e1a386c6230e19128e20d84a282c719c40b1411f82a2047a211c0eb11890f3e1f383ce8197108c065405d844a017240fc749103d26d606c930a863302ac18c431f81560c7a18dc0ab063526be0d291649357190c8a749918e0a4112432c6d710c9261e1b591be8f6300dc8be422b84561ec24c1c35f2065257e648840d04923dea4adc1a32085047e07d811e92b302ac8dd493f833a054407d8501001e45ea444c59911111b7636e90829277347c0c78c9492371ac435b85248fcf101c1db85fc8a1b0b7c85e431d81560c720e9c50d2061035685181d281a33efc06a80d1095a024c33287e68b13116c04c85890ad6255a472cc912411003e3b987f7017e003c1e348db81f6444246cc1af028d232601880d90e9d0a6614c811b09dd231623980d0918713840b49296818300c43ae874f0ece1fcc06083c7084e0e441dc48b3904e02bc14291e48687011c299852d0685123e64886710dfa0f642f58e97091e085c78a8fc5028a14a2457ce2b1906117c71748a185420a7c6c7489998e231ac14e8c82912f009c0158186912b03ac860489387e20ea2448c0db01be30022cecc910d821b342ce920b005d223e0aa81388197097c065809a8aab1f647ad8f0910f21554446c6030e25222e8198f6323d522260ac84fd033a14f47c6886290d70e74918485f8312453242ec325231520be7178c350852389a416c62f08a5209638e864f06a50a9e12a82a68b0f161c6ee481f8c821984348480f831234ba3fec2f9183d145e1bb85168e531bbc394451784aa145a394c5730e51169610585a48fcb15b43b08f0e8fab1d8445f47cd80863f6a3e5c63f0b991eb6749924c8f5312d489e44b19ea2184425847a58d621afc27a479d8d9a13ca3cdc8c50aa10f16328829287570f143fe40a381020364051930a83df037c13381ef0f4a1e7c3ee87670756003c053477787f64ba23b1c03100823e423abceed20a60862383d085015647c22d9c70906ad162e139900c8b0f0be466045498886158229bcb8901b62c7a24dcfaf09e5121e35e86c90a4a0ff474d43f381ae07521e7c393078d0ebe3d68136841b088c11a8237046208345bf439f87da3d12106c6290b52185c2d78b5f10ba2c92067ce85231501ae3438bf0807f0fd424d8f730a6d00e627f8ba2800b001401c803f00e2017e07381d4807f00e402f80050d7a187c2d485ad23362f943a581cf036206cc3a34039800a00e4067803f163e16a42d681cf041a00e40028b1f126a2c6c1cf8b090c3e189c2d58af103122c340d48b2109160f3c774845d163100fe58f893516da0e7c584803f0d9216a42d686b5233615241dd84c722b201ac58a81cf031a0fcc0af816b16162c4c19283ae87e7187c30b81d501e61a4a1cfc165163e139c0ea80750a91033e00285a90b5a101c91983bb019e139c1f989e0841f03fc7e940cf800a00e402f80cf090e101c3448b1111122c4c2d485ad246617b401f861f0d9218a435a820f09e22f940358b15059a1f94587829d064626bc1cf89aa80d7073c0d681a70fb601ac233448796da2c7a067c05f000a101c2d485ad077600fc313861701ce16cc3ab80cf16da05b422a81cd03a5033e002805f0b661d5c20386890b5217b435e861f0c4e1b242d7820f11661d8c3738587205206c40d581b30e8e148c06784870709161e00284070d45121e24383630e0e161c2c58b8b04ce2daa3b1c757041e1a2431486170b563ddc149475781ce012420386890b5216b41dd9233007e189c31486170b5e059427382af08aa42f4122808905c20a44017812706ad16ce343805e8b17260c1cf898680d3187c30b869280bf00142c5806900bd162e002893517e10fce313861722d107362d785ad0092022401786c90d9606ac0d2811480d3101c03440cf81ce1af436485ab1d52148c0d5881e80d3187c30b80ce80bf187c30b868e807300e402f800500d2466c2a44069800a189c2d486170b5a0734034816509ce466c1dd919508a9033e45d869480d3073c2d5845b1dd2033c1f980b5007e1af436486cb0d861ad40d781a900d61d5c03480671f8d01ae35e86c90d961b0c35a806501da3f1a034c6cb0b56116c77480cf07e606a40da858b0d921af40d78525016a00fc36186b50eae3f1c0358069113222542d98897111a224c1e2837117691d5e36486b50b161d8c278458b96da189c30b85a90b5a10141dd90d108a90736002803d126a03d40e643b582a23e3a0e6c6c90d6a3ebc278409988b615dc2c4405f8072162c00285a90b5a017c201893501ea02641dd8427039a2bec1da903a839b16a42d68403077616ac2508ee880bf001405a861f0c4e1d5c0e6805e8eaf02d430f862700be00fc35e861f0c4e1b2436586c30b5216ac2d686b5009e3ba41fd8ea9116a122c1dd8b490a3645647a78fc6839b187c31385ab1dd2122c754858d0b5216b41fd83bb116a185c27391670399162e01c80b5000a187c31383c300be1b242d485ad0d6a100c49a80f50a920eec213858b207606343ab927b09e11d5e0b2858b0b5216b420183bb084e40ec0c68f648b17026449a8b00876b06340e6c07103990ae61f58cee841b11248cd83ba836f139c849405f8912242201cc039000a017c0db919d000a02d40db82b9041a189c314809b007e1af436486cb0d861ad41da81151f8e) (q (ReplayFast.packedGroup 6 0x1d2c36286bb0a462fcc7d7862b0c321c242af856109b240ba0cbc6c50d76057c0b6852281332f740cb80990aea06945a981ab03622edc5ee870b0c563ccc1bd858906be290c0bb88fa8b132f741bd8b410e161b145138a6906520c9496c8b7720562e521bdc56d0b12287c1bd89b88b130dd41bb89a88aeb2f7431586210916065e0cb856b0aee1c2c56d419797ba065c0cec56d1535065e04c870b153a295c0cb8ad516a5065e3858a3314ae069c1af8bb681332f7438586c50d7618ac3108575032e148c5a0816d240a122c58e8099033a16220cbc15f028e042c5a9920517ba1c2c315862109162c7404c81970b1316244a3472f87de0e4c3974b078e7a1d2a582c6170c4e114a556c45f0032446c1e74a9581560c1c36749d993b2367c1168d6a93b308bc1198d6493ab36141138da0927f08dc93048f38476086244fc6fd0a49002e14f800a910f118c49f484387d2117449f480f88c62ab23b5ce53189610a472147418e7e06d43a046a998e6117c6df469d8caa118422e8c8a8c8f315422f8cd48b3b27646d9437d996a31546508c9d1952054c54a42e7901e30720aec8f711fa057480f82f105e60b9c3a48925113e1bc4099837d121a1674484866314d6414476f88d68b3b0cb448a437d82ba407c8658749124a04cc44f864f15fe156448a8903069e210c78481cf1faa243c1be8e8b12110df617882f30d961b0436386b914d62a842c6825b0ed613642ce415d91ee1b0447e815d06fa249445e8567119e04cc1288fa10fb23c243238909122a493420b890f1ea2218446346479f16275448a890f118e12d41b9437d91fa2bfc173889f0c8e1bc4467813304a2348c7ad90ab1dbe221c329865911ae3d7c1be8921121215cc463848f121d191e17388cb11e609441a38f5b110e191a0aec74911ee23f4492889f05e20bcc17386f1119e04cc7d0815d253e3b7c7ad89030cb2235c4438a5312123d7c1be84a10ace3ccc4634647875e23c231ec0f10b09057644f88fd15fe094431e8fa1215605747ad86531212221c49086471ebe159c2b99005121d19761d8802e849f18ec1278701082e197434e8613106621d4769869f1fb91a76354869d22ad2bfe47e8afd86be23da57dca5308a52be637c884e91cb05ac07a88e495e702ac9584af1897a14fc2794ad38e92407a374c0490dd12ab606c893e8ed712f454781e50d9d09de13b81ff83ba07fa1e4c0ff07ea1daa004c45f0012446c1e447038b861fe4862440781e2100c90a42b783b60adc02684070b863b5c9698a5323d915160b68544868b0d144368702945b1fbc11f89c28def1bdc47d42f5804a0bd20f1c1e30439263e0bb879a9317185c38e49818e4e25fc4c0898a92ff263c2b6857312fd263e4c7856913110dc61b88377145929a6530856914d12a5619382ce941f31246ac818919bd0bd601182f4940b38249438e129407043c3679003030d27fe39089959f2615724c0c57d1301255e4ab856d0ae627f24abca050afa27fa4a7ca0f141615a4501494b9c0e32fc2648e168af316d44ca4575929615e42ba856f1579252e4a589570ad2253a4a5c5730ada252a4a0d1b304310cae378832a917305dc2b484b50f3517be2b48177082a22e2272ca9509c9026604c856d0af22502272c5ef09ca2b4a160c2c11f7e18c2301c7d31e0a05dc82385510c222ab21bcc6030d3e153a17ec3790af205ec17e4aed85e208024c3c2eb068d21be2d0886f0e251fc636784ed074600123e2c77709e51f0678682188f7f1fc4836479f86d61bc417689870f8a21b43894211802608422dfced70b7e3ab23b6c63922763f522dfc5fb0b9113de12c85be801b036c3e087bf0f3e1db427b800d01792bae12b92ea95cf190433087490d1d270e18c82f1043101568f28054910b00c406f8f44837b039c0de476b82aa14f47c6888e871b0dac1c683a68e63186c311843b23ca0712397d21108521daa352c0ff031e05fa34dc69b0d4a270a381c7130e2217fc34d8ef4875f15b41a7872d0e5e3c24833400b844e43b43b880bd001600341d744e182d213849094149835e0522306c6f1069e3c242b687030966153c304860d0e624c4c43f434f910a15b4422834f14462b960bb88f695c7233c473913711f90d3e1a788850ada2114511434f8ada22143ec834f0ada22143974ae18c2a1cfa11cc23924a52b76384865f1e450d2e1a58f5b0aaa21e434f871095ab05dc48544a7894e3262568ce8523fd2b1e52286ce958b1b842794ac38bba3ab2560cc0d188e13fc61f4aaf86ca3bf443f87d30ea21c443508e708d5f0dac3574aad8d5a0d32553c21f044201ec01683dc8dd3324437447db99221f6a0e6cc910399007e648801e954332448254a9f9922440254ccc91249d0f5e64883d68fc332443f046479922191a3ffcc910ffd20866488820952332448974a8f992236ea546cc91213d2a2e6488fc4950332447e34a6f99223f0a536cc911ef5216e648885a94d7324478a4a5399223c0a522cc911e3d284e6488efe941b324476249df99223aea017cc91005d01f6648807c93b330cc1338d70834306841bd83771445275e3858a6c93873f2c2a848c582a604da444c3f511111c1e0b487068573011c15c44cb806a132a421c56d108522961b088a4826b1c1409a448f8b1a123a0b0c15f02c10266393809886d3) (ReplayFast.packedGroup 6 0x191478c4bff8c36188c34a4a9d8b1e2a743a34bf99a92332c0c48c36816342f40588827011e122a5efc61908b248e2588cb110cb9178e6af8c4d0312338a190c2570cca0b2c149869303b6430c19085e31d59289e2228694938333246a381891869223644689c1053a0a845fc49c197be2ffa446c88d0312270414e82a118bd2706630829f1a4d22365138ca5053e31421b8c9c106e2294222ac4550cee18c2068c0eb01a121be33091c08d031a0431846338eee4a347744217858e08563328217042a3f8a1f3c6430c6500061f3845f000117067ad85c08c7318e4249886e86f31c4c1bc87108d5f1bc435745058a0a0d942b683af0ec221fc2a78751111931ae8708692952f190c54b4c6586c24bb243dc4a70c3621ea319c4590d2904d67d58633026a21d262dcf070e2221b47978e630fc5315e198838c98a7180c1b28c5298ab167c3a9834e98a721fc1d74c4f9e761c721dec455083a0ef2621c6fb0e8531067d9829d054231b261fc78710c5203e1f4880e80130fa4004462b999a30e40c48d4a85cf0b9c65741958c5630fc0c8819518b930fe632819b19cd18ae6428d0f031e352a30cc6190c56114a61ec58f10f930561c983e707951e6e0bd879a981b42f425b81c89263136494b47f390c6003c3c4400180a21d74000874f0ee21fcc05f83cf190d24b649685771261301e076927a8fb706c43ed4bd5a0562f52601c70524d5129e33184a69193010446442bf81260afa600c15122291c8e0768722885f19042174703848a1c0a398c62b0e612b762d58adc97f7107495e44cf8cc6133a060c0d90181160e2c6858297ef00cc80b44b18ade12c23d6c5690f591a9e1b386a697d716ac1ee4ba3a3ca2e8a5f4cf6723f911b685e827908d9262e35a898a976f1bec93c4ad199a6353c0c48c3c954f2dc42308bc6923b2b4443149199b7233c41928da09227177c55341878e12061a485c6270c3e122a0c3cbb7030d241e2c6848c920b241c489890b0ada2412489c56b0aee2462483c91d120e160448946a5810a1a925f1c325064633aa5efc29f18291da6070876897472e8c7584bdd8c5e079c53549939c7e37e41c48dcc930338f46fb83891b9525fe4c0897f13252f6e027802f148a0e5c27a4adf8dca44b215fc2bf1d952afe0d08ab7a1e206844ee49a386da268a3e8ca4f12f62a1c94f8a2a85bb2adc55f87d115bd0b6e16e82db00f92f5e8688a0e97ab1fbc11082f106312f46120820795da081a5e3cc53180206246314ae1804a078443447239ef2443a390c7210e461ac4570469d83ce294a334cbc71c89195634e86690ca92f3e1ac8357050e0c725e1c0dd01c631ca5bdcbc316f522161f68884979b0b047374bcb904a1b841ab4825904a0d5a3cdc4b30f352f2611782291ac12f1e2318c8c978b3574670818918952f0e68c8d95064e37aa5e0c1ff0c612efe3ff831e977b07fc2e28630976f0b840874bb59ec22c725d9c1e104312e8e32882790c612e8620d8daa973b1ad436586c91501284e02491210112284a584c65116122e5626c8452972706246164b8d831230ca5c5c65104b20a4a5c3c4990cb92dfe57587ef05252dee6e18d951bd634645bd8c8e96db37045b680db19192dee06d815300152dde19483271bc92dd66878ced064633e249dc93b1ab92dce830856096db2db46e04b658d8204524a0c0af051a4792450c28123c50b0e16189409133228444c8b651b6d2dc666b8c41031235425b7c4530ac12db668b8de91b2632345aec15316b920b630e882c96d7052c0e441e39d5a078c18e4b3d9a8233040c48c30889f185c313844e88af185c313845695db2bb418d465d94a6197459e4aed95da0c5a5b4cdd9071236b25b2c2a31af9284e36586c914252d863ff831a8e1b02e43f7870c96bf0c6c18b86cb01712d76193800a96b70bc418e428385063bba450c8a111312d561898292850b09cc142863096a7185c314829496a3022c08281868827104c0574b4f8c3640d230ac61525812d363859238851309d41444b49880a0eea0b4c1691fc12d161988a309613194422a492b96121de21b4c36912560d944984b43858e0b34026862f04ba097c59e448994d612225a0cd631b3a0be4655428b99e637441948d8081730a2c05c4b3f8c36496259ec02f148a0e8259ccdd519720be46b64b37806600dc0188c0696672c643ae4b1580862c52596c033006a00c46014b1b87fe3d4a58ccb1916352ca619283291b052c9659183dc942704545094b238b5a3e92022c04300892c8685a8b1d8cde3f8a4f1c5d113c50116022804118ad2c6e6b582311be92c6611782371aed2c5e026823b00f92c560208c5a962700bc588c7ff02292c3e30e825d04ae3b6242ec19110b91da63bf876924692c36026807c96170c9c19b4b098f062172323c241048e0c5a1bec64706f92b561b3836114452a760d6852894af013c1fd807c94870134521457984ce15e2521c7ff005e076c18f439f808e0e7a519c0db01be2fea513c29d0542313a4dcc6432601255e2139234929f255c4a749a98a96153427c84c70aeb218c83c81f086f700dc7f540998aea02641bd870b0c5618845fb859909ca2fa4245858982da017a1bdc0990e120dec2ba8bf30ac2157c2138bf7098e13e42cc8be90a2213645eb8bcd08ba47222bac7090e161d2a1bdc70b0e12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44243ac802f0f061d9407c813725323162408c74d0e821fbc608888d13591d063a690b30212328c14787fd04ce20443a089770aa246b44b848b986ae157c69e8cbd10d70474854484782ca3f823d6c55f1c36340465e8dd91c2a047419884fd14691d366558c19031234aa3a0c975235a25e2390d141048a19245e04713948a096431886ab906a10ec8fd84ee814f3e14053469b971a330a033c067026518e61988311166a22e45114299a3ca0a622ffca2b092628c21adc331146d019e2ff863900ce0d6c0c286410cc20cec1888ddf21ce37c41c286951bd622847738599184605946fc8cb50352062469a46398bfe019c1ad81850cc20cec31c874121ce1be46f8869b035e40047c383e108022b9a34dcf271bf206b427e8cf88c730cc459a8a31108e28aa2ffc35b0e9206122becddb0f26375a27bcdf31bda16646f44077867615a459a8dd709fa33ca033c18506b61d242c88f270c823cfc358871f06a63ed4390855d0d7a1afc36090e310fa1c2c2be84a5034e06c40d681d51f5e00f403b8067158a045410f8ea913962d9c27b8aa08afb1d2432085911e7e1ac438f86bd1e4e21f4336870b15ce1a54141886b036212321c2cc6d13e90d6e1c2835b02662b645428aa309261eb4564438582660d6c2b083570bfe0cec2be83848bff158481c886d1e5e0d6c19d86ab0afb0cc46ec43858c7228bc2b58a3886b704cc0c28591067615841ab8dd905ba0c461988a3a830b0c440c289f3070a286c4a78a0b1ac61542188c385030a0d6c566903910ee1e544368e95157a0d5c5308177062247140c58251139a027424e898886b70e1409981850d3507ae33291d6830b0e1409981eb129e2a240c2857d06b627aa0c2c9f1030a28221adc6ef06ca2abc79c85ff10fe1d4438941eb870a26ec1ad8a1913760e14099874d0ae625fc0f584e48e9b0e1462b8a25207221b47318e950e9a287c2be8a1c944b290451e8185144918e65148a2f0c7228f24ddc38506ae26ec50cc561254d26ee1c283570e9626ec5d78bb11f6a1fa47a681d521d609bc0b28f489377164c68b4385870a04ca233c06508cd26460c48cda908f124c3d64385908e2b2c4238a75108e344c4238a19108e2b2c423838514ea2b6c55b88b985d622e24c7c4b5131d0e164238991108e0e14384911f1376164c36e8ab30ab247646b04847908e253c54489ef030a281a544c9e918a627f2423c8470ae615b455c4847908e2ae46298a5e908f315c5118185147d1efe64880a121b91bce5e591d087571bcc1d546dd8dba14b43df48258312355a2e0c52d15110dde1bb85c125d91c86412872085bb0cec70d8dd90ad22cd20f5cc5f0ada157c55d81eb108e40e20f5c56701621ab494492f9074607ac16e499195b629d45cc899c8d3729d41758adb15de358c25a856902ee1c4434d89909b1303347b54d779b9a366c6fc8c9716ba34825ccc2eb04a205dc1a68f63173133fe27d850119fd122e0d7848a9adb31f46808dd91ad736b45ae8d888bab3c74347448b8356122a058c663217a3e8c05842ef85de17526b2c85720d625ea6b1ca190dae2bba6b0c33b1be5354e41b8f5b130629320c2c3650309222e0bb888a9aa31afc279488b86be222a689ca4d15b62a1c1af81771aa133f63778a5e8afb1bbc2be8345896a0d121a4c34910963c1492646ab947e493451845558aaa260a32bce0d1c1613f467e436786ce195c355471585be3dac97091a123fa3ab459f470f89fa13ec68946ada5123aa426745519f9605dc7e485508af712d42bd8d531da51546387886d1e5e05dc2a985510c221ab438a4d5f824e04526a9cf09257131261b68e88970331346248719185d288606e8b81093d1b7e70c8d0509fa3882355d2670dbe1aaa4f6d01509ce3fca3f8c6bd0fe126ee88f84e48f9328844dd89ed0f9229c26a8c4b51115353e0128eed059935061ab835905e207d418e41878116061c25b4d27a23e0e0a68bc4e51c4133be26e8e1c972b45ac3218b9498ff31fc6ed8d031b5e2d746c54c39987236e406f8c8496bb036c5ae4ced9b920e246f94cb79a6e32dc0c48c2499d715844c04b6996d237fa642cdb91a1e32146f28b5d1b21215618a885499cf0e246ef4cd98dc21c7a66bcc1f19ab32c40c48d30928333544a080b299ab11345d14cd3845208cc6bf48358d6a1b2441a8004926b1ad4364893509e52c1600283a31609333e97f8f20998336a46fd83891ba932a65a98a95051d3016019803118091fc635a86cb0d921fc2652c52f140132466488a7a98230cc414547fd980a1ff460847b593f614b450041dd83ba1ed2342c40323bd17e67df86850cf617e230dc61b0c461a4a0ffd17303fd31ae3218c6a99430fe41fa8e50993b110c04c9112993318545c24c938c3a18943494c918a5a29e2352c6a520be476a462c3251189272e8f689ca87830f041df807b20e52f46296890e94d34b4c5e848b384fa2f4207bc0f71165209e0788a69104d22ce459828514d3403422245e18bc229a24e5c7771e2d23be37786f111dd07fe0ff82ca938f271c29689ca82fb05f48b84c8f88fa09840f28318991b100c1fe83a0991718c48f2847c990f44fc52e8692955312d43f245038a062aa42968ab298e312ac254807c98db01e49774c6184b200ba0b3c1f502cd317e2b38fed09c91a0633b868098a3) (ReplayFast.packedGroup 6 0xcec0d6852321a20252127c56b049d0de62d59238855f147452d852283ef0fd41e8412f826204bc8429128830b31fc66b8b3513f215ac09940a7954e27e204ac31119ae01de59a8331026615ac5184045871232b201cc133030a025403b803908ce46448738379008a21f4871821f0cc23cfc793864105321ac436086bf0d7a069c0d881ad0e3a04541a985cd0aba2b1475480a71e2e12345ee842114d607dc52e40a79e4e06c41c2865513f101161bc8185012a01dc01c8591035206cc0d781b50cc2190414c884f0d7e1b0408a86b10e3a1af419d91911ec2439c233870b06a6098c7b5821f008a17341c2855d15ce21bc5be8ac5055e228413d82831ff6053c212807f165a181c36e8a0113f22f2456084950926125c0534379830a025403b83791e7e19048d74379830a02540da91b4812b0d5c04a418b8d823e6204ac0950ac201dc70e409586ae04cc01c8077030a062c3308f3f1e4e190c87386b10d7e069c04a42dd85da263a0c5c133007201dc0c281a9036a19847cc864321ce1ac435f8095853213ac2254077830a1d241ab8077031604cc01c80948563385c27f8d02812b158416e8a0080ef0d5c04a9307059206940d3818b026600e40c6833b21ce3e8c03b844b1a06380465f8ddb098e24ac6004203a2de31ba04ac13321ce0614330818b00721c2c0c6844b012a0dfc39b81b1035a3e8c03b8e1b05622eac10142b1a1ce01dc8c8833b106a0de41f18c9d176631fa03bc077056227f21bcc33b19ae2cd415883119a7e32fc0c48c2e856301dc2b589f6812b00e409990e708960614330818b0e8e18e404a86b10d7e456204ac1850cc2062c3a386bd0d7e1ac431c90b50072439c19d86430e161ab40eb80f303aa057c0e48379012a157c18882b08997057c0e4418b830a1d240c2818b0e7a15841ab8039067606bc1bc418b86ae0cec0998643030a00e439e87390e6a16442b3870b031a06a40d981af21ce0de42af818b106a189c01e9197089b139c22943799bb237fc680832513c9062e2af818b040713a4423418b8abe464423390e70406466c079868d0d120f8c03e8fcd19ae053c9078cd7166a062c36887110aa221b44f4931713cd062e66b8b3505a6190c22682631ed612642c583790b0e21dc43c863125a6114c3a9818b0eaa4c3412c8ca30762167c2d080e1071e0114117802f194a442407c84cb0f062314674458b906e3c243aa8877071e1c4456a899e889b335c59a8c05084e081c651822f089a21b443b8f2f0ea6062c2cf85a101c232942c38631261a01147b8924d117e27a22c3c40f1fd20c42226c85712d9080e2af846721ce075c04e82030da2062c43b8711142d062e3ca818b140e05dc4f7444b8f6a157c70a43e381de162c88942038406113422584ee83af335c3a68389196d019e0c48cbc807306140eb80670072069c7934067830a1d241ab8066862313c421b84f280cf06143a4818500720b240eb81330676069c87381a500ce40fc7d186b10d7e0c4482087ac8623439c19d83111bb6375c2cc8dd51bb200f4083c43d09e500e60c281d70072438c43e833b00ce119c8c8821f020e3c9c0d6835306ae0b847b390410cc23cfc35886c10d7e04542e64107a1ce190c3308f3f1e4e1ac40d682990e3e041a14cc03d02ca3b9c34a41079e7e1afc35884eb0f5900e6099818507c6161c0d681b1030a1cdc873833b03ae019c3858299208200f40b28d4d03aa04ac01c80ed020e3b8c26b84e908a10a660c28749030a161c39d81ad0362439c19d81d700ce1c2c3218fa300721eb41888ddb19ae375c14c87928b0f06141f181d70c720cec03381850b0e1d2445c4587a16a439c3858835207e1ac439985868c7314740b2805f0391161e32190b308ce439c1018cd70d5a0c422bdc2a1138d0c461988311166a483c2bd8a3083af0614099856700ce1c2c19d81a9036a075c31c869b0d5619342c38661109e1ac435e871d0856444a2c3d0410676161c36e45cd8e16173413d82710d3a0a0a2e6c64d0e3a1c2c34a881f086612a421e85fd0512173236eccb51a6a062461146ab8ace157c2c38df68d37161c6ef46398ace161c1f1863880e301c42274639a0820cec698886b1961161e19883110dba28da0ebc185036a06a419d90e700ce075c35886bf0e6a3d9c1ab84eb02ca075409580f30006339c70144eba2b21a6c6a141d780ce075c2758f6706ad13ae0eb818507c71d241ab4273995a47741c489c083af06142c881af036a0cec873803903ae3e6201cc5ad0b562e4459d8ba507c600e418841d7830a019c38581d7007a059442381d509d213ac076845083af061439c80670b2204cc0d481b3035e06d4385818d0c864644233833b21ce075c07691e50532489410181d50dca01e40a78587050a09cc35545879ed647943498cc10bfa1c344348b411766038c60882fb071218e217dcc7519e6002c6c041d7a166464419d856703ae12742c386891f9a3b6c65187fd19aa0cc49078b3505f61544511458783fe1d02101d15923ca1c4c91241d7a166190c8c884670676159c60288110d1a1a248cd80f305ca3f340ea814f0b0e1fbc9698203182211ec0eb888d19aa483c59a8a230dae1542446cbfd186230a46098c2701ba45422c3c49904c630142138ca30ffa2ce414b858701c24c3412c882d07ee08c460880450762)) (q (ReplayFast.packedGroup 6 0xf642fe83d703dd075e0d8863903ad07be38c86e10d0e19cc0e28077039207bc0ff84e709b2086a188c0c7038a022c8af85610e320c441ebc51d035a075a188c08b038a031c069855d00721a1c8cd85610376296c38c915f0ea907fe3e581ff070506ee25e85210a4618cc37e84b71589034e04580d314b607140da833b0376075a069c0392336031c045856123221a8c0d787090aba1b842c686870622146442380d2862306bc0da81b30072022c2ae84bd037616342b380c70ce617b403b889f0a4a48dc37580bb0676125205dcb3523b217341778177034202ec3e48e7f0926293a0f7cb4f07ad031e0f781c5011601dc01c855d0ac2190438c83110cc613ac063869303563ebc76a44eba0ba198c38486e1097a466c8c88db110521f8401e8935158a14840e489cb08d206041eb8bbc8623158419d919b070a186c6498add062212de28e8a5b22da3f9c29041ef811600e42b081bb0b1a071403b818d067646440d981b5035e0e1430d8c9315ba3da40eb821f03de45b20e2c1c50e3212ae045856089532cd48ec85cd18b6483a0e2c1c50ce6022c2b08709084346448cd80ed0d4616121ebd05107050716045855d00721584384918100ee0f5c8c8919b21a2465c8e581c5210220d40a1808f011a4684628879287af00e40458561067619048fe8077031a16348c88385038a42040d781b50d2600940f581859dda1d32069c4bd158a18cc292408b830a068c045868701a6061433980770e9606a4155c0390c862c1438487170ab2225c91c86fd2336069483b8fa324f909de6ce828b05f50616045868700ee466c069874b0e3215648209077030a06bc10dc4eb0265061604584672322466c069803900ee1d2c38c855920ee086c820915f030a14842ef90c3259200b44a18ec0843741048af86870072086c2908277116a4a347748fa30362075a13bc5210c86114c944882d083e2d3c7de86fd0bf6148c5468207259d086e820915f030b06d40eb40d38116457c8cd919108ce00e4339864300ee063407690d1087611248e5874b02861c2438c87170d464794889922504ee09640c290510f962a2c37e8583113e148c06985c707ae06d40f7c00308960e2424a418584ee43fa045c64300ee00e4045804d232207bc7a781a7034a068c0c2821b0cee10cc4148c71090e065c3408bb31fc61bf454c421b83463d3c30d8c9305562b7421041efa322022c54b8077030a086c24884ab007a43ac0f7421b8c861a4c332865f043d06168c8864301da110c34986650cbe1d2c10d871903091086210855e811701dc01c808b0096050c28e91912336068c0d6833b239612da045ca970c86022c3328693092212ac221803d21d607bc0d381a5058d07be03b874b236e15640998cd7166a47642c0835b0b9a3a4c8a3408b8072488454b842700ee022c2558443087a12a43259191105200f487585210d56130c1ee91b70dd600b4916875502e20bbc60f8dd31bba36046ce81ef1ad11d5603b83118622160466b464b8116110c255803d21d606d40d48077096f46dc0eb408b8072488454b8077192646448cd8755055603b486884490f2612dc29086ab0116192c1ee91b720e621a2155ca970da23ba4290816d05551e4e85b838303911d5603b81a9036a1d543a587190ab20cec82081d68eab06d40d98077031a03b4875874b0e321d3655f844a8e8301dc3a544218ab21d2a155c6430d261b4432f82aa853b0a7421042ab92620aaa225cdd10896368a39ecd871b460a7c63d473b858e4b8485e473982b6055455f8cf48e6720ac29d47138a42148c386c6fd07b91b46321861b08a5161e13c828d0c6107de2cc81f687a714840278a8c85770f4c06482bb04b2161a355c6b10d6e148a033cc2d00ce34f234ecce518c634b45ae8d2886b70d6c4fd458b84ae162c149469b8676195444c8be3135919a63768a4885df2cd48ec82ef0b9919566db8c831bc6342c5ae8d8e8b03160459a464d864a1f322cfc59f0cd116062e6858123b117365a289f88b3f11742308c888b17414c77582c68b0f2a2c5478b65005d09860698261057515464b7896b0ada25a2275c1b90622166426dcd3b1856062465d449787ea0fbc7024495957e3742225cc7b19f62d746c34421854231a21e8c8b50a4906e669c8cb9031230a20c2c1db15c104be11e8eec823b0b1c0769225201a353a04ac259151501de3a480390b1e198419d83570df640fc385809500ee04bc65e8ba71c36376459a811d026615ac4fc81a7036234f47d18b9301da161208ec11d06b501de04a80390b1e198437d903f24de01dc01c84bd06760d5c0c69191036206b429192d922c2087c6b640a798fa35ac680407780721bec2c7903f034e00e425e858f0df640fc385919b036206b454e80770a4606148688829014e2f5a03bc039097a0d5c2c786fb207e1c2c8cd81ad153a148c03b818589c605a45918bea80ef0cec6ec807717ad025601c858f0df640fc2b083d100721584321855f097a163c33086fb207e1c2c0dc80950072163c37d855f097a0abc2b086430cc240fc0c681b1035a2a74291882922c23ebc8688693172a46f419d83570309025601c858f0df6157c2b08357207e02541e8c1b11f4502563218039097a163c33086fb0e1602540dcc1b9112e473429183ff09b60de41ee40958072163c37d84bd055e) (ReplayFast.packedGroup 6 0x4cc2b585cc832f0ca46c240bb8266002c01c858f0b1a06d40d7856701760d4c7018d051bbe0c9417a91d88177002c19080390b1e16340da8f4f01763b9c0b28197071a0a0436e84eb0c550e3670184eb1bbd065e77381650c9e3d9c66c88a10dba18ac16f84388177002c19080390b1e06d40d781b31e9e13e40c680bb23b2368469a8cf91bca31e407f90f301b6021405e87710f0e218c4478cb5032e421a05dc0390b1e16342b380bb05ea0e341b586f1090d0bd65118a3f0faa28c205dc32105c2193c00580390b1e1634233919b232206d40d781b31e9e1c240c684bd0de63d9c3708cd9095207a407680af01760bd437586ce83d30b9c36e83890c5502ee37084bd05c2193c8cd91910ace1c2407690d1050e02bc8f384f3004e009417a8be503d23bb4886889f058e17b40d080bb253912a60b2916d239600a42c58219034230e224ac6dd0b02178a190c35706410f5e00585e303761b72190c0390016218419083d71c410c8601c800b10c200e42c6800b06ae0c82243d1d9166a1734857835a884b2dec6bb8bc30b02103e69a8cf918f203fc230849f0ee21e1c44788631be232d452d8df687af06ec6ef43218952377a145c321051633ec1938d8686f312f41fe84030a3e1ac457842ab876e1b94279419d8aee0672000c0511e8a00043c488628507054c32640ef81de370a110c5ab0dfa211a10dc3150b15065e384908509c6296c4c58220830f25cc4bb8967054e26620b1c6410e121bf432f8378800334546888c5d00023462077cdbf18e636f45568d2e818f3104173408b8c3a3e7203bcadb0ad62a92038cd1f1b3237dc6e58b5d1929002e19d80390016458406380710346022c355807702c616cc8b081710d061a3433c835706a60b8416f8283026648e420786eb01de13da0b1c03900164584063807103461aac03b868301161c943a5408b801619e43468683018e01c40d1803922c214848cd930701e607540cb808b0d121aac03b874b236e069c0b882ab1e86225c2ae84bd106a2b142918be50dd61bf477d88091dd214d49698163081e04cc2be80efa3b22cd421c856d0afd01c6038800b01de031c03b8b27084901c600580f3007201c40a181d480e300e400580c701de01dc07986830d1a19e40ea81970e960f5c038818681df00e400580c701e645848c88467233601f40a180770e961c6433c868d0d062c9c0cb85210436022e04585ad0b56073448583dc811703bc04540c79e9e031a1f1c6f10bfd031e00580c7090e0f8c03b81b5254a12548ee81b306a63dac21c89c0892b121c06383e3001600e495291dd233606d42c686830d1a01dc3a08e610bb20ef417d82df092a2dc2243c33b1e9e00e403b800b0e961c6406381b50b1a1a341f18487196e335c0dc84ab09d704cc59a91d90b9a0d6c19686f115d112ae8598495826647642e6865909261f42243c0770e961c64063849d07c606d465b8cd7087306848ec43e3964e002a190c28b064a0c8c67440c7801603bc341868d0cf2031c0ea87410e12061c190807180e21b8a190c0390016031c3a087090b1a0c840da868300ee4ab435a817d1ed60bea190c50d216d031e01c858d001619e403b919b22c206bc3a58709030e0f8c2d685ab0d921af406341878e1203bc8f182e10b09022e1f191e6806b177c429400b8e82022c01c8035030e0c8421c864103460f5c0d29307232206341a9833b1ed62dfc34d8655196631dc67b8d9f1466360c0a88b29001510e60d38321830e00d40458077084a18e403b808b006a061c19084258676283c0dd91dc86431d0401c808b0c82061c03b8035035a0f5c0d8803d06a60c841c143d79cc21c943cb86aa86231f9c63541878e82063403b808b0c8200d48c881b3036a061c0d7833b06a63dac5bf81d7957e19520c3c33b16d100d63a0808b00ee00e4076919b21a207540a180350d5614840eb81a5258a42fc0c38fa300561c320ebc64101da07540a190d10d561c94290816508ce1c2418881c9181a073413c82bb03ae42dc332873b234246f498743118c8203b40ea814321a21aac392852103621904384835307060b8413c866525aa46840eb930f23ce107476340c787ba149201ac07701161d0407681d5007243440d481b50366031c17d8143029e1c241a98279050e075c19d803909f2063455f89d91b6e342c6a38d731c5e38d402180ff027200d43c18fac85f72afc6ff42af897a13d213bc43908490886285816883ff2ca45f18cf683df3fc4922822080ab03c402a41d78cee121c222863c838b1a7469940d38cee209a063cf6b201a3da2045c0390116031c25587190e2e15740eb80d3097a1c2403b818d1e86160c8c881a70346087495481a5067607146798cb11b3a31d4145815101b60bea0e2c33b23b2068422541bb966a47642b6813281a700e404584ab0aba12f438b8709018e034c2d586fd1405034e2558077038a075c38c803901160e142ae80c70346466c0dd8faf01ae06940d39191067605c40c680d31e8608746798cb102a209da0ebc039011612ac2ae84bd0c821c240e280c7020a0abc35e81d70cc64b1a01fc429007d075e063808b1d8600e42ae84bd038a0abc37e807914b61474290889707b907160d480c681a7476417786f10cd1031e0638687038a022c01c80d3062246448cd915f0aba158438c81d7091a))) (q (q (ReplayFast.packedGroup 6 0xf8c212859109d619848c8901d0266439c8cd80ab1ec22ed47cc82bb03c61b0435f8827070a0c7497d8f7709e6031c843442580aa10948db851d01da420480684b68a3b464480e81cf036a3d3c139442580aa147421290808a3b3d3c0e781b503d3464480e81e8818f031c4e3437193460dc2287ce351b8a0e246f641c3843e086401481c28a1b1fbc5ad82188577198415d44f78e120d62275c74906b1003600682d889d30d9467e8a59102e297a271d0f721b243e2261c0ab262912de3f48592884b10942c944ab949a0d7c53a438da0f230020cbcb75064a065a13ac6630b25041e2fe8c9280e3135c8f8405587c602ac1a88071160e1d2c33086450e161cd45a681cf08ce466c8c881af0366163c2c88f6b21ce041c318847b00aa12ac2b0855f086e10cc567827514a62c9c9528d4080ab191438586610c6246448cd846706a20a0402a92a123960e3430d8165202a17f46a0866689570d44322874b09560c4c59382928957439c7b5813308ce12ac20f841d0ffe12dc13d92a5063912de0558b3f03ea1132255d0e71ed604cc8c8919b070a2dc45e3818b15a2117c13a827b254a0c7479885c1152509d659f861b03ea07f433385fc820f439c099846706a202ac12c827104f209d412d8475089a15842af8a45020e12da23ac0ab060a2b1c893444d87ae2f1c4e08cad0af6062a1ebca4509e1062e62289911aa901c6038828d050209e40c5870b08720f5a0c5c07104f20a3414083e306a2062c0e780ed25424644398818d035e06cc0da81d502ca2f3c6a086c70eae18c4163844d16f62f0c55f8c84889b110c23a8c6c82df05bc8778340831701c414081cf254206d44c0407187c60d442558071031609ec7a781cf1dce119c8cd92a5036606d42c7859102ca350418e8f610ac2157c17983e1170d062e03884ab07c60d440e7919b232206d422684c280e312ac1f1807104f6073c77392a5036a05940c5831c80e312ac1f18f4f039e46440d781b3036a2ed47b08bc50616087c03844c39ec219843228f990d22407436090650bf91136189803d167e113225bc651167e2e2c2298a4507622c4a226c5610abe194422644ab89560b7c7a78b27039e06d425b44ab87c63d3c0e781b3036a3dac25584b7957e18aa255c64506263e5c14c449599a62752243c6730cfa479221cc661144d109632186630dc63d32098c13109d23f82207c71b0a4d0f8e00581ce803b009400e802304b62a821ebc6450cc2479c0788b7c871b161c8f28276864336445bb8d0e85df0fc487a42c588862d1a15dc69721fa1a5214ec6950d2e197c2fe422181e6176a05dc55f01761582038c93b00e1080e3588d5083773b241ee416382ee2552095c55f106a444a05dd28909ce488a01cc29d0405002e19d800b0072058c7c5845b057602ec27c818d0256068c98381a50a1e08840dd84c28443338c64b8d21123a3132095c00b0072058c7c582bb017604ac82080b107ad04ae01c81632322002c7c582bb01760c8438484f9031a3d9c370908107ae14740b2803d096e08840958ee703aa06c401480d7043a35dc5bd81bb081d058e05d8425034600e416287970a421aac0b18320858b002c01c8425034e4a4415d850f034a068c0b8832101760b1427c818d1ece0e141778df9196a33e463c8c231bd6218c230808101ba2542177c13323b20e3417783e31ca9109601c800b064202ec16284672336464415d842525220f5c07691cb02863032212c00b064202ec15d8039058a10943cb81ad0d560d4c4ff44259ece42042f1838d0db90b168cd91910e1213e40c6851d20824c1c0b2803d096e1b840958ee70362121c1108029189e087421242bb80160c84162803925220b8432780bb0e1212548c887970576068c0d286ab0a421c7c38e84e307b23d0c255855d043a447c21c8d85034233e463c82a316ee26c2271c0bb00720c8424a87970576068c29086ab02c7466c44b816307b90aee01c800b0642193c24a879701760b1425b846723364644948813305c21c241eb91cb02860724355852123fa1c7c38e82bb0502110c4c99087071a16646f544ab9c7e06ec6f244958072002c190864f058a4a4405d870909f2063425e8f670dc233648c8849508b6160c25b84ab034606949628f43043a10e4261ccb5184633e448e8c78887306340dd8d771c7e09c48588438895702ec25b846723364644005803925220c8425583d6896f4c1c31c449588ce466c8c8800b06420b1437980bb0dc23d9c01c84bd25220b843848385090e12540b881a3034a4b1444b8a030dd61bf417783dd1bf232d46118cf91bd631e44078de6892b002c19080bb00724a4424a84ab97d2472c0a181c8895300cc01b8cd0858b002c19081ad05c2193c05d8709007212a43cb86ab0e3a15741628f8b1a4d0b1601c800b09521e5c8cd81ad01760b1437d8c3d09850b1625483210016193c01c81ad01761e5c355871d0aba1c7c82081a703620b8427c818d070604cc24a8257193a0a0422182c4895300e400583210c9e069c17080bb0de612a47c58383259a19c4398829907ad12a619086e100163d9c3798039097a466c0d680bb0e120e1424384a90df630f4592852889530c84327800b19b2069c37981b1035a0b8405d8709007213e40c68383092a03b4140873112820b161628424890f088425b438d966a) (ReplayFast.packedGroup 6 0x2d5c00081610a450316361861f084102ce00b86c30fe2410400283a30b522e9c1898799150501b600b80050f621a3411a8b8880d301ac227405597e2005e2338055164e005a02ac069002f005c02a82e1116e1b2c95281c3063a01b450a83e3044101b600b805505c222dc36592a5063a0d4a02ac055002e00141d186270c2e1584229868d254a1b2c3d3831d22c2031202ac0170c3e18a4361856122c204aa00bc01700aa0b8403681c3016501b630b82e10c3e015c09a4055802e18a430b806d052a0154059c1d703d22e0a02ac06d01661a1c02a40b38c2e187c11f869480db187c30b85490d2603b400b806d0c521b2c30b909106362f9c148855f016220d4059800b24f5005e30f861703421c6434881a100da1c6410282e10d9616a42d786e7002e0c740f642058e320b8402b825c834301b435e861f040a070c4e991b70342073a11fd1910de9081630f86170a9204d60e18692816718a4365884d0c2e0a4405990bd063e00141d1861f0b461b0c2d485ab0d6a04ac20690990d46285411f88e911c6238446e88df059604d446a41ed8c52185c149861f0d7a1cfc5fa8803100e1542062c835000a0e8c5cd887306b501b6036824d07aa0f8c06292a5040a07b4121803d14290936062806d254a0814365803d063503160368205018a0f8c1ea88e7254a2c9c50a424387aa08862d4824311c5031603692a5040a1b2c18c88b705c201b42d485af0d9608149528319212a2c1418d82210366031453781270ac90816036861f0c523b9c0e78f4f128a05944d0824d050225320f6c06d117601e4773406d80da01a601e806880df05940769081216601ba034c1c300d10316531805480db01b486880c483cf20a434941d78d9616a42d782bb040903167a780c480db01b436585a90b5e079c17081d706360f8c1028a1511cd075e03686cb03ce0b840e181d704bd070e8cd91910d4501b6036883503d901b630f86170d22000441a861f0c2e1a54036861f0c2e1a5431486f5048a0a4c41a81c28577075c18d426d86ca23f212fc31f0675097630f86170d29093635e86c3036606bc5ce4243800a2d8c2da8bac83d300142d48af516c615e45d641e7906a157a0ebc0050746185c2d782431db1070e00283a310e6201c46641a18fb61d1a062c6bd0d921b2c36186b5039e06bc062411d8992048a036c06d05c2015a05cc0b91915031e07884430b09026e320914a8003265c0638165232a00043af83e3018e00141d186270c2e3d3c0e78467007a06cc2298a6f024e157404d40c7800216a436585af07c6047495080c6823b1af436486cb0d8602ac7a780c4818f0c741439191040103160e7846703662a0204dcb0116ae2ee40c48b2f061605945cb83891dce2e2200bc61f0c2e005c3484055800a0e8c313861716dd005e46086948003015427b81cf013616342c781b51e9e01542b38133000246dc3a58641002e2c9c0be80c71381005e1f181cf0136163c00091b700aa06bc0d981b5232240740c6919b018a03b400b811d02ca14340eb40c5839e026c2c7800107c646dc7a781af036606d42c68133232240740c680ab04e60c1401e81650a0e0314893910f0dfa00a410e82c703ad03160558ff522b60c4406286651fc503160e1889916da19544e2849306e100068c8901d039e026c2c684f9036a06cc0d7818d23363d3c02a83e30156031486880ed2102489400b8871201a190c013808f029e059428682e506b22b741ee871d00ae1124254849516f6421c5e183f500020df2062c5671e9e073c0da809b0b1e163409980c51dce059431580c789560dac17a40c5a32240740e7809b0b1e06d40d981af031a3d3c1f181e9060a00f40b2885503862afc61c40c3988e209466e409ba1ce073c0da81b32322466c2338f4f00aa407404d80f31dce0b940a7816510e20d6406287490e321a24346859323ba0f8c14d8133031a159c22d922301962f1c0c589c116e2010406e8ca101861dc43c380c70342140c3df84e9181e217460441a18156333c0fc83d6818f2cb459940c580aa0f8c7a781cf013603cc8c882e506b219043328ee702ca40740da81b3035e466c23380c50b223d847cc81e307c21b0435f82d1063a0454317825d04be07740178bfb07423ddc20c40c58b2601541f18f4f039e026c079919105ca0d6432088710cca3b9c0b2901d21ce06d40d984670196031434780c71ece2e849448ea9116a170c21740c78c82199434780ab1fa2031c18e87030b7e13cc168825d1489031e05586cd05e20bcc3ff84f3072e1222062cf4f00aa026c079919105ca21c40e786651dce05941698133036a159c24884a10d1611ac2379163049a0ab42f3862b0b42210441e883b0f6e398c06283650c1503164ce826d14fe180c528409b839e06d40d991912336119c7a7805507c6031c01e809b09d60f8c02a8f4f08ce466c8c881cf036606d4063803d013605940ea8313060a46dc0d08665058e085c7f180c5261e177423a41a18b2605940ea80d72336119c8c891cb007a40740e790e7036a06cc0d7818d1e9e0f8c0558663261e079c32a8899038a06849318177137d079e80e850f0e7227640b2821f0bba3b740389127098e2afc7158e27105e1ec204dc16523960c4c182885501161a5c5ff835915ba026c96482bb0dfe079c23a40c7839e06d40d98f4f00aa)) (q (ReplayFast.packedGroup 6 0x33c40a9818d118a04e46dc8501036a3732226cdbf0d5211740d98dcc880f101c331844c89ef230c65744eb88ee0342274cee1195d046e5c7811b05cd047665783e50812100c1fe8dc71b7a4c246df81590726118c27d83c70fea1dec090811d09b70bdc0054413800e31cc0af81cf03aa104c65781a31a5e06bc6e6818d01ae03b407a8c1d05ce370c23092010ab6127c6e58dbd084e15743b884c709b21df46e381592119001e0af80068827256c697810302be372c88c910f09ce371c82188d91b7a06340d58dcd07e231cc0ea803d01da370c60e84610852166451040b7816e02fa1cfc237073d042e08581a320310e76013839d0825134603d822307b60e441bd44cda34a3fec6398bc308b6476a220c4412589125e8fe820d217912262378ffa889b2e3c078844105c90b1603c8b8f0237372c002c11b00ae0b143228004884303ec86482f926090fde12589de874f4bdc04d438d920628ac1d3838d10fe1f4c4c18a7c874f15b453e438d874e28aa09bc0ff065204da1c2c6710cd63ba2067c19b0652033c8f042e3881a01f412592f08417082c6cd42d184863dfa13ac38d10c5012e0258fb8842f15b462941eb8002000a0eece5d0ad215cc53f41858ad212d42a3852d20f61332096c6cd09aa0c6a001c00b031a06d40d481b3035e000c23381850e1646d4330858f0b2204cc1c281dd05c63b9c17281650259077687391b50ac2198438581eb0c8a02ac805886f170a1cd4210829504b611341108a45195106160f58185254a3b9c0b2831703fa07d484a81b9957e32da0c2d19103d61914805901d04321d32001c467250242040da8003025a0594773856116d104b60d4856100cd000e0ee81af036606a40da800b031a061409980ab01364ab484080031a62307c63a8cd71ba2375c06c803d164e1efc6ea8d9d09ce125c15085931ba6466422d84291cd9000e055809b255a19048c890810372075477380f5025a197c946869315da000c09384e704ea085c16390c3168509d6516874c825b3b9c05586410e3e026c8c882750ce63f8c5ea874c800704b40018389184a1efc6fe427583aa03d477380ab013609d498741b98156190438f809b2322466c840816515da0c5c18d8cb703f21b041798abf0cca0fdc0f18fe305a20a2c344868d161e445c0dc84890bfd0fde36086410bf63e547ff8ffd1e8e11ec56e4185801602ac9569191210206d40d481af0366063427c858d0aba0e1426384bd030a053c0b28aed062e0c6c7d885b10d821c0c2928ee90b9e136c0dc8b3d07ee17cc406853a830b0e14055809b23223b9c0c286fd226a3ab42684185897a02ac04d87090a4a073431982f1158a10bc3e581850b8e1346163874c830b4c3c332818483bb002c0da81af036602ac0c6816d16364644873879722c2163c86984d103ba4ab426e84d909af3f6457641dd815613443848641255a077466c84dd09b20bc4179867315da2d0c3e0874c89a31d2c67544b785960e0a254c8ef0dee24420bec64302fa26aa24ad277241a0f7a249c25b18c1003e06e845f001d121e47f835f11f50d5e1188d70856302ac856410194d6040401741a18cae33fc158401d86ae06841ac4005800a0072063c005018d11d6002867488db00142434439800a10e2098c005026101c6002807088d700143904261800a098222bc0050b0d034e00280d288ab00144a0444f800a1c52222c0050bf110be0028a9481ef001407b417d800a05f20b3c00502cd0a160028284884b00143404419800a31421f0c00517bd02e600280b887ab0014534437d800a11521bcc00508d90dde0028ba286e300148f34363800a2f32144c005051105a6002816886b7001457942c1800a0b0215bc005056d0d4e00292c686870014398431f800a4902188c00525a5034600280d0861700144eb42f5800a1c1a172c0050b09025e002809685c3001488f42cb800a468215dc00509ad0a4600287e884ef00148f2410f800a043a12fc00523e1097600291ee849b001434c4243800a448a11fc005224108860029126841b001486d4205800a444a0f7c00509a107b6002844483d3001477141e7800a3afa0eec0050a0d075e0028630839b001436741c386ea23e20ddc0ab03f21f2a0d0c64504ae0b7c5aa849c826b22cc5c2412b948646e2092c8f303dd031632d837681831bec54e40b388120de200bc153002d01b6047827680d710c4342406984de077202ac041018100ee1f48342802f08a45854005800a187c30b81c322c2079a002c017000a0e8c01d844f00d200f400b8bef000a0e8c22b844f084e2f8431386170b5616b459784c902b226e40dd8bd300aa1a340368537039a1f7a034c0050746005c034403b802e1b0c3f8800500d62fbc01d8723160202cc214803d17b100ee00b8bef000a2f841f886c30fe200dc59784c902b229e40628b0108522f6407a80550d1a2e2410680df116224344be906f03122d4c27c8b57000200ec0b08362818b005c5f786c30fe22f840028b2f099229e40ac813307e200dc84091fd05c22c7c02080c500aa1a345c48537046a2ac4555876d20dd031600b861f0c2e1a4c4508ba680d7005c36187f1109a01ac597910f208204940ea406b802e03145808005025610a40358bd88257005c5f0800509920314580884d0d861fc435e86c914ee24046488189174e) (q (ReplayFast.packedGroup 6 0x5e60bc8591016a04fc3a4887d14e223f44bb8a4f06ce26f20bcc179027e084437c88a7030d08462c888bd0169082e153892083e32f5414540b5827e02d41af8179114e25ec4cd838f1e4a41aa05aca730e0205e409f8977149e299c31d841503e23e2c906926f06ba26f46b286a710ea29c43de8f1107b241741048687054a02d448341f194be1db4099417982f2082c4cd820b03e205e4539920d027e3e843ec8f0915922a140998fd515b1082e09f820b0716082c16b81f105a616444de80cd23222c82105c97b03e248344c281330eda26320f8c21112ee08440f8837f027e259c1058fa8842307c41bf813f05ae0e2c4de420b9eb621e46b241f186fe05e40f882d713b507c64cd81798b220b4c09f866d0e92190440f887d0e8a3e2c871869525920d74248813302f207c453d820b139226dc4b281770aad082e16b898483e307c416b898d0ad20b741058a7083e3273c25a856903e20b744d941f1911610b44b1417991ae0b5c467413f8b2204fc0bc90e282e3164431a413f827e16440f8817103ee1d2452541f79f46106c336870b1e821d147a68f8b0492423c14286ac82e316440fb86fb02e21d24336874506ba04cc51189ad147628ac51f88f704aa17ba0fbc591027e22f452541f18b2221f40bcc74902e3292c09fc13f135a05c479a8a3b145604cc3b68a3e82e304fc93789ac827f288c51f8ae5069504de05587ff0399025632881d704b60252097c3e311cd046e3eb888302f103be0bd856f1d5612c4784887710cd033e27384490e45032e1f685d104220f2a054c41f0046124c054837c812309dc065406585ae002202ec83311061f8a02cc2d10a2640c2027c48908f646a2004c009039d013688e849e8097175c24090e8809310f42ae401f860a0732004c18d082633c40248dcd035206cc0da8d2f18e636e407f80091afe0b1c1518329003e1dc43c387ab118a462c02e8da1195e359c186800b11ad007e0c6841319e201246e681b3035234bc0da8db9003e00246bf804b1b8e05b463982a309f246645e191f71b85012e1948c73054613e40aa84ff026e36fc3c587890f5e1dcc8cc80591786084c6e185cf1f0d00260248dcd036a06cc0258215003e13e4004804d21ae371a026c01f082633c427f8dbf232201246e681b50366012c18a8eed21861a42004c04b0536007c2098cf1009237340d48d2f036631cc0da8043232206341f280091b8e13fc6df83fd08020fec6e18dcf1b7a2f0c01b91990ee235ec7ac8da1046204bc6b38b0f059900260248dcd036a06cc8c881a91a5e31cc6dc8409080a0ffc6e18dbd1b7e0e4c9238008809701246e681b51b72464410f8f61157d007e0248dcd035234bc0d98c73010a104c67880ff036a36e40c6801f1b8e223c3c487730096370c5e1801923c2466405f8dbf1afe0a6c22d8913009237340d48d2f031a104c67880ff003e371c44787890ee606cc639804b1b862f0c0da8db9010a47846bf91990536373c7dd87ef1acd012e0248dcd031a06a4697801f0236371a00fc41319e201246e681a9036a36e40d98c73232206340b680cf003e03d4026401f831a01246e681a90366033c0b68d2f082633c48c88dc30096013c00f8509249646ac23d8c1d00ca36f42148a7b16123d9c1ac8db280cb142426684e10ee230fc657404b809237340d98dc31786104c67881a918e606346df80ef089a0fa43f984f68093104c6789191031a2e3c0258dc702da024469780ff00ca31cc02480e70dd206c400f807d1b8636e46df84050a0236f419f87fb0f1a2314431813f1b9636846578329223213746338d7f005207a48bc86fd0a8501960488d2f0096371c0b6841319e2464403284f90a0236fc02783ff003e492c2a280d7026615a42b88dcb0d4a13741734065816a02440258dc7031a0194067c409080a0ffc0774065882633c40488d2f0096371c0b69191031a019403e882901ae370c230849f0ee2372c3c3886309d10196048841319e234bc07f818d009e01946df8463019e1e2427d90eb1b41033e3b987f723fe00641e78c1d1b86101c6de40918096371c0488caf23ea372a048c1a518e602446e184611786069c6dc804b1b8e05b42098cf1232206340a880fb108636fc02783ff003e492c60e91ff0ee21df43c38139118a13e46d091ab2146131c1994091834e36e40d28c730096371c0b6841319e2464407a8409009b2c3403e8d7f058e0a8c048404b882633c40c684fd02e234bc0d281a718e6012c0b2816b195e218c44487850f12370c3b28773009a0b1460e404d995e36e46789191031a020406c91ff136a033c22d829b1afe31b421380a50a1a002a025d19b08ce05c4697841319e213f40aa80432322012c02681d52396424c01e80d7183a131c6e1803103ed05c62098cf109fa063409e8dc30237104c67880ff111e1e143bd80f502e214ac0ea90eb233600f46d0811b195e07c41da914d1b9636cc263930905ee359c21e82a918da198c2078690827b13f42cc83c8809b01840d3841319e213f40aa818d0096013448c813d0f1a20ac01e90df0a79013602588391ace08c41128dcf1afe01344728dc3023b1664099404b834e36e40d28c73082633c427e852b0ace464465780fb1112370c07a811d00fa2c340258d7f058e0a8c451450f85ee09d2283c089086a0b2c44a44fb8826) (ReplayFast.packedGroup 6 0x330c011815901fa04cc05b81210efa00640088c32816f2e34005855f20c6015a059c4030299018e01e80a5008e131c0268d43002638645d88cc30166056407e8e1d00b20484099877d00c501ae2398e0e80330294710818d03560062031c04d1a86057c0528e2117623d94002818d035630cc00cc019190101660028b8c809b03d40b04047a0fe0b246a180131c32029471081ab190245dc6618e1d023a384c07a8023008e2e34005844300ae02ac5b94047998603f470c8159010a063409087790f1e0522011c4c7253601ac201843d095a485c78b4019810a1dc43c891ff0ad605fa009c15f016e006400981451ec9004e00c84090fc2042c6a180b70a26144427c815f014a38840a381ab035a320470181bf0026330c88c8e1c80273204042818d01ea102470781170046002415080db017a004c3b883ed0efa388c18682e3048a377c005914d1ae1008e7078247054e191c58b83930bd2377c7118d8d1e920c8c4f14013806632040428223008e02fc026877100261d740ab8ddf0496091c11e8e23007208ac6c640198216350c05b85111c1e13e40528e211c260fa4011818d0356051464080dd00322ab4026876f1c120e443b28e1d2232434426c8cc31866255c9174023814a388405b85111c1e384c22e83e90216011c28984f902be2ec47bf8059208604340558cc3006603e43dd800901c6040c70483cf0ff6487c6ef802302ae018a081c40503de153207cce211c1e384c22e8d431c06310c0cc836f01f2481c24640f9925a251c1ba8932816f057c0a590310592350c0ad8c330106040c6618b8d01f20294710818d0356320406c80b6837f0294710845b08c6169c70740b78266243c2b88569016d056e076815f03a905260bf81330ad2243a052c1af03a60292011cddf045208cc11b822f032a36346d98e231ae2008c70440a5835e02941a58c3301c20c3c70940a5814a0d2c61940a58672377c70c815b02160e1c6a1815f035e0294707851b047206fc0a4802b01f2330c8448e1304c20f2c2148e0904fe065486742618062377c70c815b098e4a6c13f91a5032a485c6408759084e22a2052c10b1a86020c01883391bbe38640ad8387035e011c1f5826105723d143ad87670efe1fac50880a504c6109c1d684c72086330c94d885f24a235c417b82a9078245cc71185b11b1a17442fa43ad8672377c70c815b07d600c402382611e8a1dfc0858d43035e42348218cc284c3042c6a18083070e0ce46ef815f035e08cc11b9043032a36cc71182b704c2384a1c3c1af2086330c6a18b8d069703b41c34339835e1ee40398eae856f382494d872e832b377c11781951ae109f617b83e284730fd408790891c250856751856481bf38241d680431c46382427f815507da014c06f8db307da00c460a83cf0b9e17442f8845b1b1a41bc87d80d91901037e1f6803101be08d483740cba3fa30cc01884731c1e11dc710850108f2010c5d880ff032604e43c482151bbe032c2228009056e037c701839f069619fc71140cb88b611cc70784771c42140407f819302721e243fb83cf1c121e2c3d781b1019a380c19282b70d16388c11b83ed01960f1c1e68d8d0722173c11c827c856f0e240044215861a08547118009046a2212159c21324c906566ef8bb1045208cc11b8d8d1b66388c15b802b032909fe0238051234a383a13ec40314ba202c1dc424187fe41da0cacda721720adc17981270635064613f85bd0dcd043e1f583f11c1e0e5c704402383b625641d18241176203cc1538e19032a330c94d80231bbe05ac77283f71c06383c561810f0486350c68284ff0322143c19c4195854e3864079824102ca040c082860104c234146a191551c1e384c15a82b309fe32040ca8aac80470a9c70c815b065e008c01583a305a24a6c8b9827d07ae1a2c70943d79866330c4ac8bb108520f2c6a18ac3021d0f2e3b4908c8793144c12643b5848a170c3fc90b887270904112418188ea06020f0c39708e210fc86185df03c211a40eb404d88c601321c7c6fb207d0e2e2b084ee862b0ec418a4367822a00ba1b1c4a10cc6190c2ea8f4c86ab45ac0ea4255830e23da129c6fb117a163c0e741ed84f207b2051c13317a22432043c12f238a23f202ec52d1571005678784bb097210542a987050cb201743098801100a005474780a308c90056043825504a600521a5c0eb06c5031617580c4841b084c10643318676426c86583510ab20dc414a413788ce04da04ac467012902a623380a885c7119c171431588ce124a080c46702010c3623388e485cf119c1eb42db88ce2c42169c46705b50b462338b60858f119c5df42c588ce197215fc467091d0a9e233895e854b119c54f42a388ce1ffa145c4672395098623388208493119c548423188ce2a2a112c46714d90856233885a8427119c529421188ce2912017c467005d01f6233807c83ef119c273812715f507960008f26838f19840eb41798c76145c46b41718ad63b4a064c59f0db102d600d837f1b11006e09f85910cda1c2c05a841b09463cd47d184a10c860a4426780c902f21d2415f826103ca006c0b883550362122c1454187866204ba00dc0b51e6a16447d180c90e1619b425184cf0c8605e4130802d2436429400d8a9682f302d42c8887d03ed006e24a801b038d05c623e8359063102d60bc81710169))))) (q (q (q (ReplayFast.packedGroup 6 0x116c41f8e0e807f003c70c8133002638842cc8e1300f203ac70e80110dbe341400c8cc301f60544019804300f6116c2398e0f00a60f1c1e783911c12100c21e804d14ba032c3a7863f1a861e0c01f888e80a7003c00880130dbe3864682801919860544029407b8032330c0088d05074a1f7c6a18b8d032615d203cc00f1c3204cc0098e210b32384c07580110dbe341400c8cc301f605440198043031a223c3c287890ef601847a2804d1c124a6c87b84db0241013620180a4802704cc0078e19002600ee29780608027004c707804d1c2606cc7a780e7002200645d88d4300fe116c5098c3300f601e4099800f1c32006466180111a0a029407d81510066010c0c48083219e024c1c8803a80ff039c0078e190022341400c8cc3256e1f7c013807f18662e3415b807b01260296111819502d601f2049c0fb02a200cc0218f59022101ee0738f2a809b003c70c80111a0a00645d8847703661f7c2758c330806102c94d80de8027004c2418bb101ce0af40d981bd256e11fc619907d1a86024c02683fd09d501360088d050032330c07d815100862ec47098e1d00f20e140eb8447242e1ddc26385bb0b8a01348674079801e0044682801919860544704929b08520f2a009c01919860af40de801280c3003c70c80111a0a006466180fb02a201841fa83f107f20fac0878e131c12388c707830d1bbe01e409d878b0f9e01ec7a4833680f7431421e8e1c80f300446828bb1064e07846c64047833600863af8e02801f00446828019198603ec0a880790042350c03d800f0242301c5c6400f801e38840088d050042350c0c9816d0032330c3bc8783008e218a03dc0111a0a003c71080211a86064c03c8019198605b403d800b008e15d203dc16d002234140078e210042350c0c980790032330c17b8275008f13e42808e0f07fe152a010c00f1c4201e44148e130032330c0088d05008e06340b681a5190203744218e0f07fe01ec00582f7004209d203dc0191986004468288291c26011c0078e21034a320406e88431c1e0ffc0b680a4808f481c0078e2100f220a470980111a0a006466180fb02a2320494780dd108611847078e1d02da3acc93d8c33205203cc04091ff04821dc43b784d90efa1d947048123220e0fbc21482f722061672007c04700f620a470980111a0a0064661815102da2c6c707810d1902117c0e7818d0352003c6a180ff059d04360d9920681ff0cd40b78dde808f01ec03c88291c2600446828019198603ec0a88043019e0fa41f78e0f1c1214240238542819f00cc8678f4507c61dfc199407b9052384c06b80dd24f606cc6404079872a131c41480111a0a006466180cf00ea01e403d840507fe10347078e1d01fe412443140ff9c46382470980111a0a0064661815100661e143c4877b0fee0cfc71080ff073e377c0318f6f023d03fe00c80111762038406e8c33190244140d98a12819f131c83b400f8022341400c8cc301f6054427c85090272383c3c483e9001d018e03180ab07c502960c689a880b3350c00c8cc31762016470e403f831a00446828bb11cf20e944d784791c420b040cf8e0280631a2c7114019821a00fc0088d050032350c4f080d701e6039c0768009190230cc0c78031014a38640aa83f5019e116c22f8e0f1ff6382407f87850f121d943b98763220e0b548cc40ff807e00646a189e101ae03cc00480e7190203b46198031014a38641fa80cf08b601d422f8e0f07b600b40088d05031e01cc07f888f023a4664899829b0432363208ec9e101da30cc01f80191a86035c079800901ce320401880a51c320fd4067845b08be383c7fd8e09085201d41ed83910ee21fb4449852d0265033e0088d05031e03fc8ed87710f0e3d648888235044e383c05bce231dba3632052c9e100ea3b8470e404d86ae388a00cce1d020a446470c81830352006201fc1cf014a02dc026909316a230cc26380111a0a38640aa8e0909f206a40d28e211902043406c859908c200fa052c0b71c12013470c83f1002234140aa84f91a8603fc0528e210326223c3c6882b0a7a013470c80a51c42166408640a59a8602947078e1d0a3214540088d0501fe02dc704804d1c320fc427c8165176204c406780ab085e223c0f38d710f120c046ef83f3219102960088d43009a0f0c48d811d098e029208ec0b71c12004468280ff009a38641f8815509f2033c44787330f190136677804c821b00f47094103a1a21142026c0b71c1213e40b280111a0a424c6a180ff020601ec1ff84091c1e384c0268e2103260cfc3fd878d0272054c1a08dde816f230c05b410382ca153205bc0111a0a386405b8e210a420e5c70e919f036e384c6a180f9832604f205bc0b71866386427c810301f204340ec8d42821b0044682816501fe020c44787890ee604347b240f99c32384c70e83f509ce03e2086c165036606d46408e0301b226d48f082a11b1a36cc079823b161a295c2018e0f224a384a081c0cf1a8606dc70e40f9802234148498d4301fe00c470c815509f205940218e1301c2033c44787891e8a088c1a08194819f0044682818d031e176c0738c80816f033c70e40a59c3a018e4ca855e809b2ec428582f4808f136470e4013971a350a008c0131c32004470980a5003304747104011808e004c70c80a501ea01346a180631c3a0c3c0d58145221e) (ReplayFast.packedGroup 6 0x10401a84e51c5e19bc0f640419c76342c5dd90bd031a47f486880350a42141c717403f8076033400690bd0042002c86582810112039486881d521d605945e78d410d8249c41e984e519d900ee00c800d217a008400590cb01ca42dc01d81d521d605945e786c1238e2afa01dc019001a42f4010818d23fa19446a38bbb1a1638ec1bc8e2f006b434409e8e3480630a8c09b824d02ce08c2011c397073900860068021175208fa010c00d0032008401880230e162afc5dd4031801a008485b80190cda0bea011d1fd216e106c85e800b01ca0754875816516bd0086332800d175242f48fe86510016008404480e5092e083420e89e100160bcc163831b03f64072010d00b056a46e200cc00d03623e0411f40178d761b1429140138026363a006c00d02ca017a009c1ff1a160c9c6f140118d7e12f412f400f982e0624653400d839e001c0738bc5001a003c7d7818b193606340d98a0f03623324875813d23ba2dc41c4868d1959003e5e28007001a039c0c48faf0316302c0e7818d036206cc50790eb027a2dc4346800e801b039c6078c9f0022072c0d58ce5001a008a008cc9f181e057c0b68ce50316073c006c159022e0274073800d00ce06240c681b10016462c4e082f70f161f3c0ea816b23ba0e2419b80171a5a08bc6948d2504f603a2006c117013a062400680e7002227040098ce5064a0ca48ee8d2902d642945064013800e0032008c1b1003100369408117013a00345e3818923ba00848ba8ce500221dc400980239f5e062a008c117013a00340e781b5141e002c0c491dd004245d467283271a522f1c04080d9072a02f48ff829b154e1434008823b1a59004e0c483271a5203640208395013a045c01987871af6218c46d80131ab5008604e811701ea2dc4079807323ba055c0068bc7010203640208395031200cc3af81cf141e002c0d68aa719ca071405f884303c61dc4568893f0bbe356a006c117013a2f1c0c489c1001a47741928ce502be00840ea400d813a045c4e0839500ce06240b580230396002c17b83091a4a00348bf8d2c801b0364150800c8047027406c80f3214632b417b830905423494006c22d04ce0032010c0f300890066073902903963abc0af91dd19ca0c9c1928d2905862702009cad109f23b72008c117013a20a40c5839503120044694808101b202740a8811700261e243c18773017a47fc14d845b0fde34941168fbb1192356c1f5891315a1004e08b809d01ea062443188db09f213f45688d5908de0ff4027401181b2045c04e80670312089c14f801123ba05ac1ca89b50eea1f0c40e8d2504ce0b62008c39516b9003e60d8c3507123082002c00501ae2ec40078c8101ba036406d8e13186636cc33d82e5086a03da007c00500b6035c0078e190022341400c8bb100260c7c044823f23fa350c0c681b31c421b7c70e84432452384c94d8599041d004e002800f0022341400c8cc3176230cc0708e1300261b7c0e7818d034a350c5c68e1d0aea131c024929a802706cc23b8f2d01a100160108ddf0266003c70c80230a5a001470985991c42004c64080111a0a006466180fb254a00240e7818d035206d44478d431c061e2404282a10821008600c800f00464a6c0998e190a5a001470985991c420fd40088d05198603ec019832f032a0a0c01040238022341400c8cc301f6054401f800f1c320044682802309fe383c27c8133000a384c2cc8e2107ea006466181510066010c5d8877f1e8a00c46ef8421045208cc11b8d711b1a36cc71181db0bbe00d402581911cbe0ab40eb4031802234140218019198600cc0a8800f1c32001470983f50efe3d1401184ff1c1e13e49528009046a089c05b4023801e386409980051c2616647108013190200446828019198603ec01187790f06011c44740238022341400c8cc302a203ec01f40058026003c70c80111a0a006466180fb02a2001436f928f111e38743c680f5004620ac030853a800b04cc002803b009a383c1fe800f1c3200446828019198603ec0a88043176203d42568643084e00c427c852f1ff60f6c7c3847b1c120e4432f84d106f60ea40eb807d0fba05ac3c08ddf024608cc11b82f71e9236cc711826f08d500c601d80111a0a00646618031072a15d2018c04d1c1e03d401d83fd0022341400c8cc301f60544021806100b2033c0d48eaf1bbe08cc11b80311b65013600280131902003c70c80111a0a006466180fb02a2010c1f588871c4200ec06780f5009a38240298055084e09f4271405581ea12b40018f2c80a7003c70c80111a0a13fc1f58019198603ec0a0403b8922003c70c80191986131c94d84c91c3a10f410a8a04800b004c640800f1c32004468280191986054422d803b000a383c27f87f3031e03d46a18053098e4a6c201804d08823874619806300a9014e008800f1c3234140028e0f09fe116c00c8cc3007603d407d81510086033c0268e09079e1fd43bd803f824209f4091400588b6004c640800f1c3200446828019198603ec5d883fd08de1b7c947888f1c3a1e243b991ff000a30ca01dc133001e00ec70c40138266003c70c8bb1002638842cc8e1300f200fc1f283eb00d6034201fc079001e386409980131c42166470980eb1c3a004436f8d050032330c0a8803300862ec401f84c72536100c21e80b3009a034490b83910e9e)) (q (ReplayFast.packedGroup 6 0x73439b81a7035a024c6af86b32322466c01890cb0aba0d443278b27232e139c5a782490c2a4c3c84e83a0806300c4029835107c5014e01890b302660054043805f0a06017410b8a590a5a014a02ec05d1555017e01881cf0016021c93f80152166150c09980951c2e01f4272805f1f460d840d88dfc812b49fc0e781b5157e37f2043c031039e2b4c005407d874e1782036c57101b9014e00a8a5e8063245402989090062249400a890f026615a4036890d014649cc418881b0756248437c87491e7e3e640da859480db1b84018807d1249014e01889250e120b8447e88d706c201b42dc805280fb15641354053825e0bac00a890f026624542b4890d0146150c3cd8053118d01b60188ad3124900c600a890f026624542b487090062242417088d703820db443f87d3010e432c2ac80a318a900c600a89151f4e243a00ac2630e1200c403e86b90d821b340e7818d001604bc0998253012a2414492891511fa24241b280c50ec2183c79488d724e621fc48687d3130e181404b80150ab213c427681e905960b7c109806d03be2cfa00ac915113a226c00a8902812f00c40e7800b122a04cc129892511fa0d941a78753012a242429580970b36240a04bc031039e002c0978253124a04cc04a890511fa031446b8909122a1d84939890d0a7e1504169807d0d821ae4384816906ca3ca443f87d3130e181408d88490d9a156456f84f5123e0e8c36d82cb0b6e10c42f6861a812b073c018807d0d721b34384858304a6002c04a407d84a600c4384807d0dc212f40e686fd07c60256099812f04aa2494490891511ee15b47a5836b05d222043e3832b0b4a082446b825725c20b7c332895c80fb00c40e7800b122a00c40058925006204bc0058081121a12cc099856d069e18341d78f0910fe153c3e98611130e23aa018c1cf203e0d44865864f0e1203ac04b81d720a2096c12c803101720a140638c93024a0254179807d216e4644078407d8b1a0402018c64f01d61c2404b81d704b2096c118901f06a2432c05580310b1a129c06784a10d1a1a1c252855d051e1ecc0fd807d0a8204a40a187c50a41033e07580310b1a407c80287090c9e025c0eb825904b6040417980ce80631c2432780eb012e075c07b80310d821bf4067c3512336464480e86b31fbe2c9c083403181ee033c32780eb0e12025c0eb825904b608c41a890cb015600c40e6815d000606bc2ac882d07661e5c1e840f78e12193c075809703ae096412d823120a2407c3a48383157e06341a8868d10460a3c0fd87ef01ee00c412e8c8d0fc2112a07bc3510d82024a067c0eb012e414480f874907062afc1a880771c01025e31280eb203e0d4438480cf059610642128097024a19e464c8851216e07ec078c749070606348cd901d0516057c3a640eba1960d4407586c101e210ec5a78b270d6503c61a880eb219603c45938343169d03c686583510d8215744f686230c5e193c384831b0662429412390d323da080a075c62f06a2432c055864f0e1203ac047841f169e0a5c2ae81fd097a10bc8cd916123da13ca075c64f01561c241a880eb0c5e432c0188231073210740e690150aba464c17f830715e207ec006854100fa03dc0788225169d03c6311835101e204d207bc62f203e0d44865868906864aea075c02d004a00c2074c35f0aae0396527838d150d03861c7874a81bf1f4c3a88c650d421c4206ec56b157103661ba8d231cea211206bcbff0116190403040b7a02241c405b899c81ab062c2cc8b7081a3331c66285991995033e17891b903ea0c6411e82b0807300e439e40cd9132004c4d240cba44a4204012902d04ed007e055801e8193158402a855e817f05cc0b140bd9806220c7a540b7a03e04ba059d081189901de099819d00ed02962b68914808319c4020409d813a29940b98952813b05d40bb8936812f19cc33e81d6812b0c6412582b0812700f4359405f9d7a017a048c0ed06e102263a5800481070d64002408184da121a03cc16b00f101fe13a84db0ae901ee22d83dd019101e600580d480d734746cb83271be5018e321845280c31c2c0e3405f93a215a44e6405b839e002c05582af05ee1e9427784c71052016c13190d11f5e1dac0738c9519c22f14625929903461d9c68f877d1801016e099810321021dac5e28a7b034e06a43a181dc80ab015448a40598036231a02ac5591246015449288fd00b204cc467863b00b6243c09987a91211016e02d88c724de235c127890880b323f402a80590266016c463801b1249016e128856f02f63aac258834d1e121a8443b8fdc80b3234c00d81ce80ab23f4099855900aa245c4688059075e21fc3e98d2311f101662ac81c300ab1e7c02a813311e215b417e88c711da232c0bc885700b221b44878e63057e3d2c47a40598dde0d1202ac79f18b623c2029c13f0b22061c19d8dee809f17ac8c385e4809b2afc71e404b800e01260d281ce808f15a416e4045800e2f1a008c6b70021010604b8090807f1b1404a403b84220b6a01ac37706e1008622b8b5e8033065c190401383fe004a006c6b90f39001e0068019006a08fc3858b591776001c2cb870b17da06641b440078042000401a800d047e1c2c00c8bbb0d8a1aec04480070a52108c04c836e806b001c0108001001a42f4010818d003247f401d80cd007e351c5dd8d0b1c76) (ReplayFast.packedGroup 6 0x17400d808100f9006e02e807b11fa025446b838111ee006c7d480931eb621e482c88cf121a0b5c03a808e812f23f446b836100ba01f603e8dfe812b017447e809500fa2bf46ff409586fe073a049c059234e247a047c20b11ed01d62fd807481130bcc17882a3072e0b1203cc2f31abd01d632f863f0dca17242e587ef24424b4202dc05b1a361c3c68e405b80b6395c2808e4880b71c3c80d40518b32030a019c9e100ea05942a540099c3a2f14450908101da47f40048263050e0a3413c80af00a2009c0478033098e016c6ae8ce1192a35e407e80db045a01e4044816d1692137c202828b0b6246c40f98df70f42055c982408999c22fcc2638e5917ee0f941fa90210776024c7294033978a03b4057802723fa014470e9081050e098c45080091aba338464a8d790066036c11680790112025472c815917ee1d6c95187a3077e16c40f9409582da46545e2408987ca0ee472183f1011101e617b82f900f237da049c6b70301022683b8e58809b0e0c0264087842600d2041c05522b200d2014c025005204aa00ac01501c101f600a80c880f70054044406f802a0e2a00ec015003901b600a80ba80d700546a04065802a2f3a02fc0150e95017600a835880b300544914057802a258202ac0150abd014e00a8928808f00542b14035802a1582018c0151ed900ae0418015805600c400a874915b6073c01a80011e9e06d453a8177095634da01ac1cf026600ac01880150e922b6c0238a7502ee229401a89dd03a22a1c4a18aa51aa622fa01ac0150e9200c40998077039e00ac02388a513ba250c02b4015839e00ac018801515b6014c53a81770c8202ac38f80010266011c02a803500af03a452640558062005453a802b15b605dc0998aa5117e20dc7ad84ab016d0056015864100a602ac38f8001002a3c9c02a81cf06fe253202ac02b0c82014c055871f00023c9c1298661098604cc00a80d700ae073c00d80410532069c2f1404180da2a6c2b48a92806b198c00a894309460d8a018c3950062299c0188133008e073c02089cf00aa196454d8035147e2ae42b980d880ab00c4023929f147d01061b282510cb61cac6244035857e28fc94f865315ad00c6099802b039e014c0558641042e15b401a80010e4a000c0d9855914b2010452a841b094216349738a5f19fa0f0c0188e98808312cc0158133042e1abc5114035826615b40158217008e073c0298035098601042ac8a59096601544a18a230d5e295202ac015137a253403240418056005405980a1149d00d68c880530156190400a8709006a1c940209081244a03b4236806f089243ac26b4041826615b401580470082014c05586410e4a085c3938c2f013e0284072855914b21e5c70b852d0a6214cc52f80591c3e01549408dda80b3466c00a8687076a252c9448063221e2de420e84c50e25015652c88ab115a04cc00a82370bee429c37685b1065a473c52a4041a322014c023801500aa35bc34492a5164e010202ad191002a1c2491280ed08da01bc87580419df62bb201ac02b026615b48cd82170c82005438487190096010402a8b8101a64894076808f016200d40138a550cbe01ea02ac1330ada00ac6ba88ab115a1c9c0238015013e0284134826504ce03946e48fed0d123b9c952916114aa396c58c814f1cae02f41fc85f68083014c099802b0ada00541898041004a3d0c9128a0e8083014c18981330056011c2b6821701561904384805521ce297c67e8e571f4e41d42968a5914aa26f402082e680ab014c184802b026615b48c88217039e015437e8a23043a0dac03581ad1c750156099802b0ada014c1848df30626337c181919b042e0bdc00a870906b60934257823114b21e5c08c8e57099239041da839b1cb63fb420f823714aa0d54357815f02263472023c04700a70f8c0154047805600540238053133a04cc10b897680a700544c64047815600ac3a4809b03ca0d741298133005600544c2898d12ee011c4b9402b80560054467402b8056014c129890e80a7249409988f711fa029406c40319032206c782888110b21824394402b95fe245447e84b5026615a438284f9002a233c128802b09522494307811b01b246341a7872d0fca2124409881510fe240c3e98347006214e43508185121a3d9c02a82a5123e18dc0298909082e0cf2029c0150e12488c33184a1083605f2015c015119e094409988f700560dcc02c4031802a2b8a015c8fd11ee233c48482511d4a3d8c0b8401580562454029801515a604ba00ac02b026600c400a890f120623f47ea88371eb6471446b81cf00a60dfc018870915f2113a029c02b0266005402e805f00a6243a02fc02b1229017601580311205014e47e8aa9124900ae00a90e700a6073c01883e3219615741a880150c9e1c248cd9191000601740158165024e3b9c0ea861501ce0d4c5b5405da3fa4b14265828a8057014c01883e3219615741a8864f00be1854147805d03fa00ac6438ace80bf466c865855d203e0d4438492a50cf20c6c898831707aa47b4006405d87c60d4424e901f0e92193c12488970371014e01883e306a2432c2ae80530d9a1354359405380a61b041f183510e1201748cb81651dce32a202ec03107c6432c2ae835123224074898919b203e2b148f687090e9212da029c1cf00620f8c865855d203e0d44055870913da))) (q (q (ReplayFast.packedGroup 6 0x1c0018295254a0c6c01a86c11c3600840168f3e800f00d400f800d039e002c0c69191003a098c0088007008a00049408009141e14348ee8025035a00b4656800f038a01d4448829f010a3df416c402d826600448b0868d01a900960e7802125020004006800b002240fc13986c10095008600e801107062afc4e0401f801a073c8c8919b003a005c322828b012247f40af8661070607ac0e4401d802e00341658011039e466c8c8800b0042107c20e82a3003a0a2c032816b063500760e7800b002e00341658021083e10741518665000a0a4416f80250c8a0044149801f03ea0754106815f022a01e435f803f00aa49c400e4021839e002c0028665001a0b7c8cd801705961914008809125760a4c18481fd23da007c7d781d500de053c0af804723ba004459b800d05be0a6c1318007031630ec6568891162a08cc177401f801a0b7c0e780170596039c07a8095003d005e00886c70042005c01a8b59166206245d480591605005e00b8621001a001416f81cf004b06cc0da82cc802f1c2c00681cf00420b7c4a1805f2322466c31091c110521f8400b8ab480431c2c3638011157e0e0c5958b4b03122e7c02c8af6803b1394507400f80224074286800f0389003602e9191000a015c008807b25021acc3858661062e2bb417982f1019618fc033808703ad001631786250c5a00440068005003a0b2c02b8abf2502008401680570c5e1894316828900024abc18e401d80ba0074317801100ce009403980f301ea426c1f18c93062e2bb42e18063006900960e7800d0022002c35986cd004a07ac7d7928123220c5c10382ab00a9009600586b30d8218943a3807a803b03b4806400d804a096c12c81cf001602ac00e837f0266063431786250c5a00440d681b1250246440da802115d600cc1448271063a003436682f30086439c3cb8bdb0181010e3668011214213c40c58cad008a07144e3829f001d00ce316862f0022073c0058625004a4a04010802d8d660c5c1888067001b0bcc12d86250c5a187401a80550112025c414800c804b00740e7837f0016004402e802b0e6e00940339281232200d402a8aed025a020441482aa804b0174806808d2136323a00ec05f005618bc31684b6800b001431786250c5a004402f801d0002073c81f800b0d820174144928106390076002805f0c4a18740088dff039e4a048c8803500aa002c5db831b062e04b405590e705e60bc404182ab09e601a410083b1049100160028e3d002200d4215862a8023073c005801102ca466c8c8803d1dce0a2c00e803500aa190c0fb84d509ce00b401281bb07ce116430c86d1026e17f4750805f0dfa010a00ec06d0023465c0b281cf001602ac0088643003a00cc385866103aa00f41aa829901ce114420e841f054601c439b86fb22ee0722019c0110c86017c01e90e1053100760b28ee7003a00f41aa801f80be2ffa00ec165001602ac321870b003a1cd401e83550442114420f80890575007633082988023073c00381eb003a05940ea919100223b9c005818d2502007c6ec807b0e16198437d926f176e10bc4e181ad014d007e00580ab060a0c2c02f887b00ee397200ec1eb000e002c0999177039200cc01e8099007a0c1418981651dce02ac02e801d00a24afc1c1873704b6096412f8211003d00ce8bb80331c2a00f469e8e1b1a0203e47084009806a0022032d19123360a2c0b28058805300b4014405180ba46448cd805102ca3b9c029c28b00a50146099805d2322466c0288059a5420192028c0530c0e178c8b0805080a719140458e8700b1013e45780cc809701f435940438df2013a01bc1cf1e9e069c81f4015809600d40e781c9084e012c04e84c70266005420d84cf090a11cc04c80371a1a352471b8e3102aa010c71484e70892332c1e58c368087012c71b8d0d1a92072407390eb02aa131c21383a313c2003466583cb186e115418d8056806f04cc26381c901ce012c01b85991a0e13f403f89e101a100de0998d451a1238b48758de1006e15cc2b48ada806f054c02184c7031a01fc0568cc70f1205942738ee71c4a36d401b83ef01c6026a00ac01509ca014a04ec0550095005600a81cf0b12072200ac1cf0a42072400a92911c7e38e46a58d0f01f238cc239807680a7017c71f404b872a014c0e4804b0035026e1198f44812f025c10981f5167d025e229831503ad02561bf821a80b3191414e405780b2073a029c939125e015c029835f05da3fdc05f88c680a7015c36a894900ae1b4c34f8053148e254c463809d0aa9014e04a869f012e014c73d88c7125e2554445893c812b025402b409780ae215c4368e951f4224ba04ac6d7025d009e328802681271c2c0494079898201e203fc18d00fd00463628010804f009c05440938c8610e2047c64306f9020608481f9076e192437283e10566186417984c10486045203ac229046635f2029c07500a501f613d831c80eb04cc493898d01de25da02cc00b003500fe2628213007d006e02c8133003623f449285051229006e47e8075003601f416f825711fa02d41bf926f1e7a243c104890911ee2bfc48a92fd1cfa1db4369890d1206247c97c8349124101f647e88d706c2006c47b91a7123e219403e9269025d01f61b08865025e037c42591a71242174c48f4075918e03bc48a401b80ea006c04a809680eb) (ReplayFast.packedGroup 4 0x3a003c00100aa001400b80030522073c005919b000e007c01082a307ba456c1ed40078002015400181cf001a191400284d9086e01840038499036606ac00a4007839e002c006801d2322191400280170002000c21b81d70cbe087c8dc806100aa134c22482910022001c01781af028a0022010c003001a073c00580050022007c151800f005207d4032806b254a0f1200fc003039e00343228005083e1264030902f036606ac7d78014801f000402a8003039e002c00b8011054600bc01d8acf0792439a003c2a306cd00060038005002e000c148800d039e002c0c6919123360074322801100020a5401480ed051642dc10c90eb02be35b2000c017000600340078027000e001414881cf001646448cd801d0c8a004400f850d00d60004076828b216e01640af82f30546084c030842507062afc011804e800300340e7800b002200140018007003e01ac00b800f052202ac1e2808f0606188c01081330002283c0128737039a00fc020401f86124a841e2400f801e001c001801d000a024c026400f80222f12004c4e517f1001e0038e1d000e003400882811789001e0e7800b001a464400e8011254a14348dc9161000602ac8cd80170c8a001433c80270d121a340eb82e70f6610741de803105a1000e0e7800b001a19140028011003e)) (q (ReplayFast.packedGroup 3 0x7c44d34007800a075407a8ee7000200dc37c86c1250246448cd86610e16015c3228b8506a617f40829064800b00140b280572336464402f803d1dce014c015400580be0004085805705ee01240e79191250200ac0c681a71ed62afc2868ccd1bca343c00c8d9101f608a40894003806a015421e8ace800300343228011039e002c055800300020154002841d076212fc817849a800b000402a8003001a073c005801d002e19140028011000e0e0c0d881ad0cc2018424c8079040a4a0421982a30096025a003c001000600340e7800b2322466c00e8645000a00440038abf0cc201845db9281083e10dc768850d2372) (q (ReplayFast.packedGroup 2 0x42c002870b0cc200dc7a78049039e466c8c89281112e3d0c36086fb0df2069c87383df043a001c0b2831d0d66017413d86451ed607f414483530bfa186c00180131132016c4d34007800200147a19191006e1be410e919b112e1bec1ef90e7039e069c94080491e9e042c02b8ee7163a001c02e81a10072) (ReplayFast.packedGroup 0 0xd80570002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30984 : (runProg 6 (evenMask 217) (s30984,get4 s30984 0) p30984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h80 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30984 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z913,(R (R Z5387 u60 60) u124 124),Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z6727 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R Z7738 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R (R (R Z5690 u60 60) u112 112) u124 124),Z1116,Z1116⟩,⟨Z2020,(R (R Z7000 u30 30) u64 64),Z2020,Z2020⟩,(R u120 Z2899 120)⟩,⟨⟨(R u1 Z404 1),(R Z4839 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1317,(R Z6014 u46 46),Z1317,Z1317⟩,⟨Z2207,(R (R Z7253 u30 30) u46 46),Z2207,Z2207⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z624,(R Z5158 u112 112),Z624,Z624⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z6453 u30 30),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2415,(R Z7578 u30 30),Z2415,Z2415⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5424 u91 91) u93 93) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R Z6835 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R (R Z7767 u30 30) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z248,(R Z4196 u91 91),Z248,Z248⟩,⟨Z1137,(R Z5737 u112 112),Z1137,Z1137⟩,⟨(R u120 Z2059 120),(R Z7067 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2918 57)⟩,⟨⟨Z462,(R (R (R Z4895 u60 60) u78 78) u124 124),Z462,Z462⟩,⟨Z1340,Z6090,Z1340,Z1340⟩,⟨Z2237,(R Z7291 u64 64),Z2237,Z2237⟩,Z3207⟩,⟨⟨(R Z730 u16 16),(R (R Z5205 u60 60) u124 124),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1706,(R Z6538 u30 30),Z1706,Z1706⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7642 u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,(R Z6870 u46 46),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7812 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z304,(R (R Z4721 u60 60) u124 124),Z304,Z304⟩,⟨Z1169,(R (R (R Z5799 u60 60) u112 112) u124 124),Z1169,Z1169⟩,⟨(R u121 Z2119 121),(R Z7135 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2938 121)⟩,⟨⟨Z523,(R Z5004 u109 109),Z523,Z523⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6212,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2272,(R Z7360 u30 30),Z2272,Z2272⟩,Z3259⟩,⟨⟨Z748,Z5257,Z748,Z748⟩,⟨Z1764,Z6606,Z1764,Z1764⟩,⟨Z2601,(R Z7674 u46 46),Z2601,Z2601⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3840,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1070 u93 93),(R Z5558 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1986,Z6923,Z1986,Z1986⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u4 Z347 4),(R (R Z4791 u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1221 120),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2177,(R (R Z7169 u46 46) u64 64),Z2177,Z2177⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z5054 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),Z6358,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7500 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R Z5321 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z6674 u46 46),Z1816,Z1816⟩,⟨Z2659,Z7700,Z2659,Z2659⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5395 u109 109),Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z6744 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R (R Z7747 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3935,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R (R Z5714 u60 60) u124 124),Z1120,Z1120⟩,⟨Z2026,(R Z7018 u46 46),Z2026,Z2026⟩,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,Z6030,Z1325,Z1325⟩,⟨Z2220,Z7260,Z2220,Z2220⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z657,Z5164,Z657,Z657⟩,⟨(R u32 Z1611 32),(R Z6478 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2421,(R (R Z7593 u30 30) u46 46),Z2421,Z2421⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z5445 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z6842 u30 30),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z7773,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z264,(R (R (R Z4359 u60 60) u91 91) u124 124),Z264,Z264⟩,⟨Z1153,Z5760,Z1153,Z1153⟩,⟨(R u120 Z2068 120),(R Z7106 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2926 57)⟩,⟨⟨Z482,Z4919,Z482,Z482⟩,⟨Z1358,(R Z6130 u30 30),Z1358,Z1358⟩,⟨Z2241,(R Z7328 u46 46),Z2241,Z2241⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z735 80),(R (R Z5214 u91 91) u109 109),(R u80 Z735 80),(R u80 Z735 80)⟩,⟨Z1734,(R (R Z6556 u30 30) u46 46),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7646 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R Z6878 u46 46),Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R Z7823 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z322,(R Z4752 u78 78),Z322,Z322⟩,⟨Z1177,(R (R Z5814 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2151,(R Z7141 u46 46),Z2151,Z2151⟩,(R u121 Z2942 121)⟩,⟨⟨Z541,(R (R Z5018 u60 60) u124 124),Z541,Z541⟩,⟨(R Z1470 u30 30),(R Z6230 u64 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2292 u124 124),Z7367,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u120 Z3292 120)⟩,⟨⟨Z757,(R Z5277 u109 109),Z757,Z757⟩,⟨Z1788,Z6622,Z1788,Z1788⟩,⟨Z2607,(R Z7682 u46 46),Z2607,Z2607⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R (R Z5565 u93 93) u109 109),Z1095,Z1095⟩,⟨Z2004,(R Z6961 u30 30),Z2004,Z2004⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z366 68),(R Z4797 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z5861 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2181,(R Z7217 u30 30),Z2181,Z2181⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z587 68),(R Z5080 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1559 32),(R Z6386 u46 46),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2402,(R Z7512 u30 30),Z2402,Z2402⟩,Z3376⟩,⟨⟨Z864,(R Z5331 u93 93),Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z6688 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,(R Z7719 u46 46),Z2663,Z2663⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R (R Z5405 u60 60) u124 124),Z941,Z941⟩,⟨(R u53 Z1874 53),(R Z6796 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R (R Z7755 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3987 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,Z5720,Z1124,Z1124⟩,⟨Z2030,(R Z7030 u64 64),Z2030,Z2030⟩,(R u120 Z2907 120)⟩,⟨⟨(R u65 Z430 65),(R Z4875 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1330,Z6054,Z1330,Z1330⟩,⟨Z2224,(R Z7271 u64 64),Z2224,Z2224⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z717,(R (R (R Z5175 u60 60) u112 112) u124 124),Z717,Z717⟩,⟨Z1659,(R Z6494 u30 30),Z1659,Z1659⟩,⟨Z2447,(R Z7604 u64 64),Z2447,Z2447⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5461 u60 60) u91 91) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z6846 u30 30),Z1951,Z1951⟩,⟨(R u117 Z2752 117),Z7784,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4579 u60 60) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,(R (R Z5786 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z7118 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z492 u78 78),(R Z4965 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1395 32),(R Z6156 u46 46),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2253,(R Z7343 u30 30),Z2253,Z2253⟩,Z3237⟩,⟨⟨(R u80 Z739 80),(R Z5221 u91 91),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1743,(R (R Z6568 u30 30) u64 64),Z1743,Z1743⟩,⟨Z2560,(R Z7650 u30 30),Z2560,Z2560⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3799,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z5531 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6892,Z1972,Z1972⟩,⟨(R u117 Z2789 117),(R Z7838 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z329,(R Z4766 u78 78),Z329,Z329⟩,⟨Z1181,(R (R (R (R Z5820 u60 60) u109 109) u112 112) u124 124),Z1181,Z1181⟩,⟨Z2164,(R Z7151 u64 64),Z2164,Z2164⟩,Z2946⟩,⟨⟨(R u4 Z548 4),(R (R Z5029 u109 109) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1544,Z6270,Z1544,Z1544⟩,⟨(R Z2318 u46 46),(R Z7384 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3331⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R Z5291 u109 109),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨Z1799,Z6634,Z1799,Z1799⟩,⟨Z2623,(R Z7688 u30 30),Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,(R (R (R Z5578 u60 60) u93 93) u124 124),Z1104,Z1104⟩,⟨Z2009,(R Z6978 u46 46),Z2009,Z2009⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5954,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,(R Z7237 u64 64),Z2185,Z2185⟩,(R u57 Z3012 57)⟩,⟨⟨Z599,(R (R Z5094 u91 91) u109 109),Z599,Z599⟩,⟨Z1564,(R Z6410 u30 30),Z1564,Z1564⟩,⟨Z2406,(R (R Z7530 u30 30) u64 64),Z2406,Z2406⟩,Z3385⟩,⟨⟨Z888,(R Z5338 u93 93),Z888,Z888⟩,⟨(R u4 Z1833 4),(R (R Z6698 u46 46) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,(R Z7726 u64 64),Z2670,Z2670⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R (R Z5416 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1888 53),(R Z6819 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),(R (R Z7762 u30 30) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4032 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z5727 u109 109),Z1128,Z1128⟩,⟨(R Z2051 u56 56),(R Z7036 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u120 Z2911 120)⟩,⟨⟨Z447,(R (R Z4882 u78 78) u109 109),Z447,Z447⟩,⟨Z1336,Z6074,Z1336,Z1336⟩,⟨Z2232,(R Z7282 u64 64),Z2232,Z2232⟩,Z3200⟩,⟨⟨Z721,(R (R Z5184 u60 60) u124 124),Z721,Z721⟩,⟨(R u65 Z1692 65),Z6526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R (R Z7629 u46 46) u64 64),Z2459,Z2459⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5473 u91 91) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z6855 u64 64),Z1957,Z1957⟩,⟨(R u53 Z2761 53),(R Z7790 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,(R (R (R Z4663 u60 60) u112 112) u124 124),Z290,Z290⟩,⟨Z1163,(R (R (R Z5793 u60 60) u109 109) u124 124),Z1163,Z1163⟩,⟨(R u57 Z2100 57),(R Z7131 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2934 121)⟩,⟨⟨Z515,(R (R (R Z4976 u60 60) u93 93) u124 124),Z515,Z515⟩,⟨(R (R Z1441 u91 91) u96 96),Z6170,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2265 u60 60),(R Z7356 u30 30),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3245⟩,⟨⟨Z743,(R (R Z5227 u93 93) u109 109),Z743,Z743⟩,⟨Z1760,(R Z6586 u46 46),Z1760,Z1760⟩,⟨Z2585,(R Z7659 u64 64),Z2585,Z2585⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5548 u60 60) u93 93) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,(R Z6907 u30 30),Z1976,Z1976⟩,⟨(R u53 Z2820 53),(R (R Z7845 u46 46) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4783 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1205 u56 56),(R (R (R Z5835 u60 60) u109 109) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2173,(R Z7162 u64 64),Z2173,Z2173⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5039 u60 60) u112 112) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z6280 u46 46),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2391,(R Z7392 u46 46),Z2391,Z2391⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R (R Z5304 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z6658 u46 46),Z1808,Z1808⟩,⟨Z2646,(R (R Z7693 u30 30) u46 46),Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,(R (R Z5669 u60 60) u124 124),Z1110,Z1110⟩,⟨Z2013,(R Z6991 u64 64),Z2013,Z2013⟩,(R u120 Z2894 120)⟩,⟨⟨Z387,(R (R Z4811 u78 78) u91 91),Z387,Z387⟩,⟨Z1302,Z5998,Z1302,Z1302⟩,⟨Z2189,(R Z7247 u64 64),Z2189,Z2189⟩,(R u121 Z3036 121)⟩,⟨⟨Z614,(R Z5113 u93 93),Z614,Z614⟩,⟨Z1569,Z6430,Z1569,Z1569⟩,⟨Z2411,(R (R Z7563 u46 46) u64 64),Z2411,Z2411⟩,Z3412⟩,⟨⟨Z899,(R (R Z5370 u60 60) u124 124),Z899,Z899⟩,⟨(R u4 Z1838 4),Z6718,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7731 u64 64),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,Z5389,Z914,Z914⟩,⟨(R u68 Z1857 68),Z6734,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R (R Z7740 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,(R (R Z5695 u60 60) u124 124),Z1117,Z1117⟩,⟨Z2021,(R Z7005 u46 46),Z2021,Z2021⟩,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R Z6016 u46 46),Z1319,Z1319⟩,⟨Z2210,(R Z7254 u30 30),Z2210,Z2210⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R Z648 u78 78) u93 93) u109 109),Z5159,(R (R (R Z648 u78 78) u93 93) u109 109),(R (R (R Z648 u78 78) u93 93) u109 109)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z6454 u30 30),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2416,(R Z7584 u46 46),Z2416,Z2416⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R (R (R Z5428 u60 60) u91 91) u93 93) u124 124),Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z6838 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R (R Z7768 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z249,Z4220,Z249,Z249⟩,⟨Z1146,(R (R Z5750 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2060,(R Z7085 u30 30),Z2060,Z2060⟩,(R u57 Z2920 57)⟩,⟨⟨Z464,(R (R (R Z4901 u60 60) u78 78) u124 124),Z464,Z464⟩,⟨Z1346,(R Z6098 u64 64),Z1346,Z1346⟩,⟨Z2238,(R Z7310 u30 30),Z2238,Z2238⟩,Z3208⟩,⟨⟨(R u80 Z732 80),(R Z5210 u91 91),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1712,(R Z6542 u30 30),Z1712,Z1712⟩,⟨Z2507,(R Z7643 u30 30),Z2507,Z2507⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5487 u91 91) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R Z6873 u64 64),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7814 u46 46) u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z306,(R (R Z4723 u60 60) u124 124),Z306,Z306⟩,⟨Z1172,(R Z5801 u112 112),Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z526,(R Z5005 u112 112),Z526,Z526⟩,⟨(R (R Z1446 u96 96) u124 124),Z6214,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z7361 u30 30) u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3260⟩,⟨⟨Z749,Z5259,Z749,Z749⟩,⟨Z1765,Z6610,Z1765,Z1765⟩,⟨Z2602,(R Z7677 u64 64),Z2602,Z2602⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3841,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,(R (R (R Z5559 u93 93) u109 109) u112 112),Z1076,Z1076⟩,⟨Z1995,(R Z6928 u46 46),Z1995,Z1995⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u4 Z353 4),(R Z4793 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1224 120),(R (R (R Z5850 u60 60) u112 112) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2178,(R Z7171 u64 64),Z2178,Z2178⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z581 68),(R Z5059 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1556 32),(R Z6362 u30 30),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z7502 u30 30),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3359⟩,⟨⟨(R u65 Z851 65),(R Z5322 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6678,Z1817,Z1817⟩,⟨Z2660,(R Z7701 u46 46),Z2660,Z2660⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5396 u109 109),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z6760 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R Z7749 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3963 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z5717 u109 109),Z1121,Z1121⟩,⟨Z2027,(R Z7021 u64 64),Z2027,Z2027⟩,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z424 65),(R Z4858 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z6034,Z1326,Z1326⟩,⟨Z2221,(R Z7261 u46 46),Z2221,Z2221⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5165 u109 109) u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6482,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2444,(R Z7594 u30 30),Z2444,Z2444⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R Z6843 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2749 117),(R Z7778 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,(R (R (R Z4409 u60 60) u93 93) u124 124),Z270,Z270⟩,⟨Z1154,(R (R (R Z5765 u60 60) u109 109) u124 124),Z1154,Z1154⟩,⟨(R u120 Z2072 120),(R Z7108 u30 30),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4952 u91 91) u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,Z6136,Z1363,Z1363⟩,⟨Z2242,(R Z7333 u30 30),Z2242,Z2242⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z736 80),(R Z5216 u91 91),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1735,(R Z6558 u30 30),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7647 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5506 u60 60) u91 91) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R (R Z6880 u46 46) u64 64),Z1969,Z1969⟩,⟨(R u117 Z2786 117),(R Z7827 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z323,(R (R Z4753 u78 78) u91 91),Z323,Z323⟩,⟨Z1178,(R (R Z5815 u60 60) u124 124),Z1178,Z1178⟩,⟨(R Z2157 u46 46),Z7142,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z543 u91 91),(R Z5021 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1471 u30 30),Z6260,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7369 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z5282 u60 60) u124 124),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1789,(R Z6626 u64 64),Z1789,Z1789⟩,⟨Z2608,(R (R Z7684 u46 46) u64 64),Z2608,Z2608⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5569 u60 60) u93 93) u112 112) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2005,(R Z6967 u46 46),Z2005,Z2005⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z5866 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2182,(R Z7223 u46 46),Z2182,Z2182⟩,Z2999⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z5081 u112 112),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u32 Z1560 32),Z6390,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2403,(R Z7518 u46 46),Z2403,Z2403⟩,Z3380⟩,⟨⟨Z882,(R (R Z5332 u93 93) u109 109),Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z6690 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R Z7722 u64 64),Z2665,Z2665⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z5407,Z942,Z942⟩,⟨(R u53 Z1877 53),(R Z6808 u30 30),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2736 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3992 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R (R Z5722 u60 60) u124 124),Z1125,Z1125⟩,⟨Z2032,(R Z7031 u46 46),Z2032,Z2032⟩,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,Z6058,Z1331,Z1331⟩,⟨Z2225,(R Z7274 u46 46),Z2225,Z2225⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z718,(R Z5177 u112 112),Z718,Z718⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7619 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z5463 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R (R Z6847 u30 30) u64 64),Z1952,Z1952⟩,⟨(R u53 Z2758 53),(R Z7786 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4611 u60 60) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1160,(R (R Z5787 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R Z7124 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2931 121)⟩,⟨⟨Z493,(R Z4968 u93 93),Z493,Z493⟩,⟨Z1396,Z6158,Z1396,Z1396⟩,⟨Z2255,(R Z7349 u46 46),Z2255,Z2255⟩,Z3242⟩,⟨⟨(R u80 Z740 80),(R Z5223 u93 93),(R u80 Z740 80),(R u80 Z740 80)⟩,⟨Z1744,Z6570,Z1744,Z1744⟩,⟨Z2575,(R (R Z7651 u30 30) u64 64),Z2575,Z2575⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3803,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1036 53),(R Z5533 u93 93),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1973,(R Z6897 u46 46),Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R (R Z7839 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,(R Z4767 u78 78),Z330,Z330⟩,⟨Z1182,(R (R Z5822 u109 109) u112 112),Z1182,Z1182⟩,⟨Z2167,(R Z7154 u46 46),Z2167,Z2167⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z554 4),(R Z5030 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z6272,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R Z2319 u46 46),(R Z7387 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3337⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R Z5295 u60 60) u112 112) u124 124),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨Z1802,(R Z6638 u46 46),Z1802,Z1802⟩,⟨Z2635,(R Z7689 u30 30),Z2635,Z2635⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R (R (R Z5584 u60 60) u93 93) u124 124),Z1105,Z1105⟩,⟨Z2010,(R Z6981 u64 64),Z2010,Z2010⟩,(R u120 Z2890 120)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u121 Z1271 121),Z5966,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,(R Z7238 u30 30),Z2186,Z2186⟩,(R u57 Z3013 57)⟩,⟨⟨Z602,(R (R (R Z5099 u60 60) u91 91) u124 124),Z602,Z602⟩,⟨Z1565,Z6414,Z1565,Z1565⟩,⟨Z2407,(R Z7535 u46 46),Z2407,Z2407⟩,Z3386⟩,⟨⟨Z890,(R Z5339 u93 93),Z890,Z890⟩,⟨(R u4 Z1834 4),(R (R Z6700 u46 46) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2687 u56 56) u60 60),(R Z7727 u46 46),(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5417,Z966,Z966⟩,⟨(R u117 Z1900 117),(R Z6825 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R (R Z7763 u30 30) u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R (R (R Z4037 u60 60) u78 78) u124 124),Z225,Z225⟩,⟨Z1129,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1129,Z1129⟩,⟨Z2052,(R Z7049 u46 46),Z2052,Z2052⟩,(R u57 Z2914 57)⟩,⟨⟨Z453,(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),Z453,Z453⟩,⟨Z1337,Z6078,Z1337,Z1337⟩,⟨Z2233,(R Z7283 u46 46),Z2233,Z2233⟩,Z3204⟩,⟨⟨Z722,(R (R Z5190 u60 60) u124 124),Z722,Z722⟩,⟨(R u65 Z1694 65),(R Z6530 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7631 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R Z6859 u46 46),Z1959,Z1959⟩,⟨(R u53 Z2762 53),(R Z7791 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,(R (R (R Z4664 u60 60) u112 112) u124 124),Z301,Z301⟩,⟨Z1165,(R Z5794 u109 109),Z1165,Z1165⟩,⟨(R u57 Z2102 57),(R Z7132 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2935 121)⟩,⟨⟨Z517,(R Z4978 u93 93),Z517,Z517⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6194 u30 30),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2266 u60 60),(R Z7357 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3246⟩,⟨⟨Z744,(R (R Z5228 u93 93) u112 112),Z744,Z744⟩,⟨Z1761,(R Z6588 u46 46),Z1761,Z1761⟩,⟨Z2598,Z7662,Z2598,Z2598⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3833,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5551 u93 93) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,(R Z6913 u46 46),Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R Z7849 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4784 u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R (R (R Z5836 u60 60) u109 109) u124 124),Z1209,Z1209⟩,⟨Z2174,(R Z7163 u46 46),Z2174,Z2174⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z566 4),(R Z5041 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6282,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z7393 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3352⟩,⟨⟨(R u65 Z840 65),(R (R Z5310 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6662,Z1813,Z1813⟩,⟨Z2647,(R Z7694 u30 30),Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3880,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R (R Z5677 u60 60) u124 124),Z1113,Z1113⟩,⟨Z2014,(R Z6992 u30 30),Z2014,Z2014⟩,(R u120 Z2895 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z4812 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1303,Z6002,Z1303,Z1303⟩,⟨Z2194,(R Z7248 u30 30),Z2194,Z2194⟩,(R u121 Z3037 121)⟩,⟨⟨Z615,(R (R Z5135 u60 60) u124 124),Z615,Z615⟩,⟨Z1571,(R Z6434 u46 46),Z1571,Z1571⟩,⟨Z2412,(R Z7568 u30 30),Z2412,Z2412⟩,Z3413⟩,⟨⟨Z901,(R (R Z5379 u60 60) u124 124),Z901,Z901⟩,⟨(R u68 Z1848 68),Z6720,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2693 120),(R Z7735 u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z915,(R (R Z5390 u109 109) u112 112),Z915,Z915⟩,⟨(R u68 Z1859 68),(R Z6738 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7743 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R (R Z5705 u60 60) u124 124),Z1118,Z1118⟩,⟨Z2022,(R Z7008 u64 64),Z2022,Z2022⟩,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z418 65),(R (R Z4851 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z6018,Z1320,Z1320⟩,⟨Z2212,(R (R Z7256 u30 30) u64 64),Z2212,Z2212⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R (R Z5162 u60 60) u124 124),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R Z6456 u30 30),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2417,(R Z7587 u64 64),Z2417,Z2417⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z5429 u91 91) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u109 109),(R Z6839 u30 30),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),Z7771,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z250,Z4275,Z250,Z250⟩,⟨Z1150,(R (R Z5751 u60 60) u124 124),Z1150,Z1150⟩,⟨(R u120 Z2062 120),Z7098,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2921 57)⟩,⟨⟨Z469,(R (R (R Z4902 u60 60) u78 78) u124 124),Z469,Z469⟩,⟨Z1347,(R Z6100 u64 64),Z1347,Z1347⟩,⟨Z2239,(R Z7316 u46 46),Z2239,Z2239⟩,Z3209⟩,⟨⟨(R u80 Z733 80),(R Z5211 u91 91),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1726,(R Z6550 u30 30),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7644 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5491 u60 60) u91 91) u112 112) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,(R Z6874 u46 46),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7819 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z310,(R (R Z4727 u60 60) u124 124),Z310,Z310⟩,⟨Z1173,(R (R Z5804 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u121 Z2125 121),Z7139,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z532,(R (R Z5009 u60 60) u124 124),Z532,Z532⟩,⟨Z1459,(R Z6218 u46 46),Z1459,Z1459⟩,⟨(R Z2290 u112 112),Z7365,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3261⟩,⟨⟨Z750,(R (R Z5265 u60 60) u124 124),Z750,Z750⟩,⟨Z1782,(R Z6614 u46 46),Z1782,Z1782⟩,⟨Z2605,(R Z7678 u46 46),Z2605,Z2605⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R (R Z5560 u93 93) u109 109),Z1082,Z1082⟩,⟨Z2001,(R Z6931 u64 64),Z2001,Z2001⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u68 Z361 68),(R Z4794 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5851 u60 60) u112 112) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2179,(R Z7184 u46 46),Z2179,Z2179⟩,(R u121 Z2980 121)⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z5064,(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u32 Z1557 32),Z6370,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z7508 u46 46),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3373⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6682,Z1818,Z1818⟩,⟨Z2661,(R Z7704 u64 64),Z2661,Z2661⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R (R Z5400 u60 60) u112 112) u124 124),Z938,Z938⟩,⟨(R u68 Z1864 68),(R Z6763 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R Z7751 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3982 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R Z5718 u112 112),Z1122,Z1122⟩,⟨Z2028,(R Z7023 u46 46),Z2028,Z2028⟩,(R u120 Z2905 120)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4865 u60 60) u78 78) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z6038,Z1328,Z1328⟩,⟨Z2222,Z7262,Z2222,Z2222⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z705,(R (R (R Z5169 u60 60) u109 109) u124 124),Z705,Z705⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z6490 u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2445,(R (R Z7596 u30 30) u64 64),Z2445,Z2445⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z5453 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1948 u46 46),(R (R Z6844 u30 30) u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2750 117),Z7782,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4411 u60 60) u93 93) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1156,(R (R (R Z5771 u60 60) u112 112) u124 124),Z1156,Z1156⟩,⟨(R Z2078 u112 112),(R Z7114 u46 46),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z488 u78 78),(R Z4955 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1367,Z6138,Z1367,Z1367⟩,⟨Z2243,(R Z7339 u46 46),Z2243,Z2243⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z737 80),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1736,(R Z6562 u30 30),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7648 u30 30) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1023,Z1023⟩,⟨Z1970,(R Z6882 u64 64),Z1970,Z1970⟩,⟨(R u117 Z2787 117),(R Z7831 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z327,(R Z4758 u78 78),Z327,Z327⟩,⟨Z1179,Z5816,Z1179,Z1179⟩,⟨(R Z2159 u46 46),(R Z7144 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z544 u91 91),(R (R Z5026 u60 60) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1472 u30 30),Z6262,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7373 u46 46),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3317⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),Z5284,(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨Z1790,(R Z6628 u64 64),Z1790,Z1790⟩,⟨Z2611,(R Z7686 u64 64),Z2611,Z2611⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1100 u30 30),(R (R Z5571 u93 93) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2007,(R Z6970 u64 64),Z2007,Z2007⟩,(R u117 Z2846 117)⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4802 u78 78) u91 91),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R u57 Z1248 57),(R (R Z5867 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z7226 u64 64),Z2183,Z2183⟩,(R u57 Z3010 57)⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z5085 u60 60) u124 124),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u32 Z1562 32),Z6394,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2404,(R Z7525 u30 30),Z2404,Z2404⟩,Z3382⟩,⟨⟨Z885,(R (R Z5333 u93 93) u112 112),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z6692 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z7723 u46 46),Z2666,Z2666⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z944,(R (R Z5409 u60 60) u124 124),Z944,Z944⟩,⟨(R u53 Z1879 53),Z6809,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R (R Z7759 u30 30) u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3996 u78 78) u93 93),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,Z5724,Z1126,Z1126⟩,⟨Z2035,(R (R Z7033 u46 46) u64 64),Z2035,Z2035⟩,(R u120 Z2909 120)⟩,⟨⟨Z436,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z436,Z436⟩,⟨Z1334,Z6066,Z1334,Z1334⟩,⟨Z2226,(R Z7277 u64 64),Z2226,Z2226⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z719,(R (R Z5180 u60 60) u124 124),Z719,Z719⟩,⟨Z1680,Z6512,Z1680,Z1680⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7622 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z5464 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R Z6852 u46 46),Z1954,Z1954⟩,⟨(R u53 Z2759 53),(R Z7787 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z4651 u112 112),Z281,Z281⟩,⟨Z1161,(R (R Z5789 u109 109) u112 112),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z7127 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2932 121)⟩,⟨⟨Z512,(R (R Z4972 u93 93) u112 112),Z512,Z512⟩,⟨(R u32 Z1399 32),Z6162,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2263 u60 60),(R Z7352 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3243⟩,⟨⟨(R u80 Z741 80),(R Z5224 u93 93),(R u80 Z741 80),(R u80 Z741 80)⟩,⟨Z1749,Z6574,Z1749,Z1749⟩,⟨Z2576,Z7655,Z2576,Z2576⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5539 u60 60) u93 93) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z6900 u64 64),Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R Z7841 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z332,(R Z4768 u78 78),Z332,Z332⟩,⟨Z1183,(R Z5827 u109 109),Z1183,Z1183⟩,⟨Z2169,(R Z7157 u64 64),Z2169,Z2169⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5033 u60 60) u109 109) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1548 u93 93) u96 96),Z6274,(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R Z2320 u46 46),(R Z7388 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3339⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R Z5300 u60 60) u124 124),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨Z1803,Z6642,Z1803,Z1803⟩,⟨Z2639,(R Z7691 u30 30),Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,(R (R (R Z5585 u60 60) u93 93) u124 124),Z1107,Z1107⟩,⟨Z2011,(R Z6982 u30 30),Z2011,Z2011⟩,(R u120 Z2891 120)⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z4808 u78 78) u91 91),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5990 u30 30),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2187,Z7239,Z2187,Z2187⟩,(R u57 Z3014 57)⟩,⟨⟨Z603,(R Z5100 u91 91),Z603,Z603⟩,⟨Z1566,Z6418,Z1566,Z1566⟩,⟨Z2408,(R Z7561 u46 46),Z2408,Z2408⟩,Z3388⟩,⟨⟨Z895,(R (R Z5360 u60 60) u124 124),Z895,Z895⟩,⟨(R u4 Z1836 4),(R Z6706 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2690 u60 60),(R Z7728 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R (R Z5422 u91 91) u93 93),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),(R Z6828 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R (R Z4039 u60 60) u78 78) u124 124),Z228,Z228⟩,⟨Z1134,(R Z5731 u109 109),Z1134,Z1134⟩,⟨(R Z2053 u56 56),(R Z7052 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2916 57)⟩,⟨⟨Z459,(R (R Z4888 u78 78) u112 112),Z459,Z459⟩,⟨Z1338,Z6080,Z1338,Z1338⟩,⟨Z2235,(R Z7287 u46 46),Z2235,Z2235⟩,Z3205⟩,⟨⟨Z723,(R (R Z5191 u60 60) u124 124),Z723,Z723⟩,⟨(R u65 Z1698 65),(R Z6534 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2476 u16 16) u46 46),(R Z7633 u30 30),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5479 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,(R Z6865 u46 46),Z1961,Z1961⟩,⟨(R u53 Z2763 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,(R (R Z4683 u60 60) u124 124),Z302,Z302⟩,⟨Z1166,(R Z5795 u109 109),Z1166,Z1166⟩,⟨(R u121 Z2112 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2936 121)⟩,⟨⟨Z518,(R (R Z4999 u60 60) u124 124),Z518,Z518⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6202,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2267 u60 60),(R (R Z7358 u30 30) u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3247⟩,⟨⟨Z746,(R (R (R Z5232 u60 60) u93 93) u124 124),Z746,Z746⟩,⟨Z1762,Z6594,Z1762,Z1762⟩,⟨Z2599,(R Z7666 u64 64),Z2599,Z2599⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3835,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R Z5552 u93 93) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,(R Z6916 u64 64),Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R (R Z7850 u46 46) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4785 u78 78) u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,(R (R (R Z5840 u60 60) u112 112) u124 124),Z1211,Z1211⟩,⟨Z2175,(R Z7166 u64 64),Z2175,Z2175⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z5044 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z6286,Z1553,Z1553⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z7394 u46 46) u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3353⟩,⟨⟨(R u65 Z843 65),(R (R Z5311 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6664,Z1814,Z1814⟩,⟨Z2648,(R Z7695 u30 30),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1114,Z1114⟩,⟨Z2016,(R (R Z6997 u30 30) u46 46),Z2016,Z2016⟩,(R u120 Z2896 120)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4823 u60 60) u78 78) u93 93) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z6006,Z1315,Z1315⟩,⟨Z2196,(R Z7250 u30 30),Z2196,Z2196⟩,(R u121 Z3039 121)⟩,⟨⟨Z620,(R (R Z5154 u60 60) u124 124),Z620,Z620⟩,⟨Z1572,(R Z6446 u64 64),Z1572,Z1572⟩,⟨Z2413,(R Z7574 u46 46),Z2413,Z2413⟩,Z3415⟩,⟨⟨Z908,(R Z5382 u109 109),Z908,Z908⟩,⟨(R u68 Z1851 68),(R Z6721 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u124 124),(R Z7736 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,(R (R (R Z5394 u60 60) u109 109) u124 124),Z916,Z916⟩,⟨(R u68 Z1860 68),Z6740,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z7745 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3886,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1119,(R (R Z5706 u60 60) u124 124),Z1119,Z1119⟩,⟨Z2024,(R Z7015 u64 64),Z2024,Z2024⟩,(R u120 Z2902 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z4852 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z6026 u64 64),Z1322,Z1322⟩,⟨Z2216,Z7259,Z2216,Z2216⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z5163,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6462,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2418,(R Z7588 u30 30),Z2418,Z2418⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z5430 u91 91) u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R Z6841 u30 30),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R Z7772 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,(R (R Z4303 u60 60) u124 124),Z251,Z251⟩,⟨Z1151,(R (R Z5758 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u120 Z2066 120),(R Z7103 u46 46),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z2922 57)⟩,⟨⟨Z476,(R (R Z4918 u60 60) u124 124),Z476,Z476⟩,⟨Z1349,Z6118,Z1349,Z1349⟩,⟨Z2240,Z7323,Z2240,Z2240⟩,Z3211⟩,⟨⟨(R u80 Z734 80),(R Z5213 u91 91),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1729,(R (R Z6554 u30 30) u46 46),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7645 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5496 u60 60) u91 91) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1967,(R Z6877 u64 64),Z1967,Z1967⟩,⟨(R u117 Z2784 117),(R Z7822 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z316,(R (R (R Z4748 u60 60) u78 78) u124 124),Z316,Z316⟩,⟨Z1176,Z5806,Z1176,Z1176⟩,⟨Z2136,Z7140,Z2136,Z2136⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z540 u91 91),Z5011,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1469 u30 30),Z6222,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7366 u46 46),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3263⟩,⟨⟨Z751,(R (R Z5274 u60 60) u124 124),Z751,Z751⟩,⟨Z1787,Z6618,Z1787,Z1787⟩,⟨Z2606,(R Z7681 u64 64),Z2606,Z2606⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R (R (R (R Z5563 u60 60) u93 93) u109 109) u124 124),Z1088,Z1088⟩,⟨Z2003,(R Z6958 u64 64),Z2003,Z2003⟩,(R u117 Z2843 117)⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1235,(R (R Z5860 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2180,(R Z7187 u64 64),Z2180,Z2180⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5070 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1558 32),Z6382,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,(R Z7511 u64 64),Z2401,Z2401⟩,Z3375⟩,⟨⟨Z859,(R Z5329 u93 93),Z859,Z859⟩,⟨(R u4 Z1822 4),(R Z6686 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,(R Z7717 u64 64),Z2662,Z2662⟩,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z5402 u112 112),Z940,Z940⟩,⟨Z1871,(R Z6775 u46 46),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R (R Z7753 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3984 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,Z5719,Z1123,Z1123⟩,⟨Z2029,(R Z7026 u64 64),Z2029,Z2029⟩,(R u120 Z2906 120)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,Z6050,Z1329,Z1329⟩,⟨Z2223,(R Z7264 u64 64),Z2223,Z2223⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z716,(R Z5171 u109 109),Z716,Z716⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z6492 u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2446,(R Z7601 u46 46),Z2446,Z2446⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z5455 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),(R Z6845 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2751 117),(R Z7783 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4520,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1157,(R (R Z5776 u60 60) u124 124),Z1157,Z1157⟩,⟨Z2083,(R Z7117 u64 64),Z2083,Z2083⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4963 u60 60) u91 91) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1394,(R Z6154 u46 46),Z1394,Z1394⟩,⟨Z2247,(R Z7342 u64 64),Z2247,Z2247⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z738 80),(R Z5220 u91 91),(R u80 Z738 80),(R u80 Z738 80)⟩,⟨Z1738,(R (R Z6566 u30 30) u64 64),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7649 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3797,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5529 u60 60) u93 93) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z6888,Z1971,Z1971⟩,⟨(R u117 Z2788 117),(R Z7837 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z328,(R (R (R Z4765 u60 60) u78 78) u124 124),Z328,Z328⟩,⟨Z1180,(R (R Z5817 u109 109) u112 112),Z1180,Z1180⟩,⟨(R Z2161 u46 46),(R Z7148 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2945 121)⟩,⟨⟨Z546,Z5028,Z546,Z546⟩,⟨Z1473,Z6266,Z1473,Z1473⟩,⟨(R Z2316 u46 46),(R Z7379 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3323⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R Z5289 u60 60) u109 109) u124 124),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨Z1796,Z6630,Z1796,Z1796⟩,⟨Z2613,(R Z7687 u64 64),Z2613,Z2613⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R (R (R Z5574 u60 60) u93 93) u124 124),Z1103,Z1103⟩,⟨Z2008,(R Z6972 u30 30),Z2008,Z2008⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4804 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1250 57),(R (R Z5872 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2184,(R Z7228 u30 30),Z2184,Z2184⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z592 68),Z5087,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1563 32),(R Z6398 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2405,(R Z7528 u30 30),Z2405,Z2405⟩,Z3384⟩,⟨⟨Z887,(R (R (R Z5337 u60 60) u93 93) u124 124),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z6694 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2669,Z7724,Z2669,Z2669⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R (R Z5415 u60 60) u124 124),Z956,Z956⟩,⟨(R u53 Z1885 53),(R Z6814 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R Z7760 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4016 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z5725 u109 109) u112 112),Z1127,Z1127⟩,⟨Z2039,(R Z7035 u64 64),Z2039,Z2039⟩,(R u120 Z2910 120)⟩,⟨⟨Z440,(R (R Z4881 u78 78) u109 109),Z440,Z440⟩,⟨Z1335,Z6070,Z1335,Z1335⟩,⟨Z2230,(R Z7279 u46 46),Z2230,Z2230⟩,Z3196⟩,⟨⟨Z720,Z5181,Z720,Z720⟩,⟨(R u65 Z1689 65),(R Z6518 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7627 u46 46),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1955,Z6853,Z1955,Z1955⟩,⟨(R u53 Z2760 53),Z7788,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z289,(R (R (R Z4662 u60 60) u112 112) u124 124),Z289,Z289⟩,⟨Z1162,(R Z5790 u109 109),Z1162,Z1162⟩,⟨(R u57 Z2097 57),(R Z7128 u30 30),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2933 121)⟩,⟨⟨Z514,(R Z4973 u93 93),Z514,Z514⟩,⟨(R Z1418 u60 60),(R Z6166 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2264,(R Z7353 u30 30),Z2264,Z2264⟩,Z3244⟩,⟨⟨Z742,(R Z5226 u93 93),Z742,Z742⟩,⟨Z1755,Z6580,Z1755,Z1755⟩,⟨Z2581,(R Z7656 u46 46),Z2581,Z2581⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R Z5541 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,Z6904,Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R Z7843 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R (R (R Z4781 u60 60) u78 78) u124 124),Z334,Z334⟩,⟨(R u32 Z1184 32),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2171,(R Z7159 u46 46),Z2171,Z2171⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z560 4),(R Z5035 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z6278 u46 46),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2321,(R Z7391 u64 64),Z2321,Z2321⟩,Z3341⟩,⟨⟨Z811,Z5302,Z811,Z811⟩,⟨Z1805,(R Z6652 u64 64),Z1805,Z1805⟩,⟨Z2645,(R Z7692 u30 30),Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,(R Z5665 u112 112),Z1108,Z1108⟩,⟨Z2012,(R Z6988 u46 46),Z2012,Z2012⟩,(R u120 Z2893 120)⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z5996,Z1288,Z1288⟩,⟨Z2188,(R Z7244 u46 46),Z2188,Z2188⟩,(R u57 Z3015 57)⟩,⟨⟨Z609,(R (R (R Z5112 u60 60) u93 93) u124 124),Z609,Z609⟩,⟨Z1568,Z6428,Z1568,Z1568⟩,⟨Z2409,(R Z7562 u46 46),Z2409,Z2409⟩,Z3390⟩,⟨⟨Z897,Z5364,Z897,Z897⟩,⟨(R u4 Z1837 4),(R Z6708 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z7729 u46 46) u64 64),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),(R Z6829 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),(R Z7766 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z242,(R (R (R Z4040 u60 60) u78 78) u124 124),Z242,Z242⟩,⟨Z1135,(R (R (R Z5735 u60 60) u112 112) u124 124),Z1135,Z1135⟩,⟨(R Z2054 u56 56),(R Z7064 u46 46),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2917 57)⟩,⟨⟨Z461,(R (R (R Z4891 u60 60) u78 78) u124 124),Z461,Z461⟩,⟨Z1339,(R Z6086 u46 46),Z1339,Z1339⟩,⟨Z2236,(R (R Z7289 u46 46) u64 64),Z2236,Z2236⟩,Z3206⟩,⟨⟨Z724,Z5202,Z724,Z724⟩,⟨(R u65 Z1700 65),(R Z6536 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7639 u46 46),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1962,(R Z6868 u64 64),Z1962,Z1962⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7795 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z303,(R (R Z4699 u60 60) u124 124),Z303,Z303⟩,⟨Z1167,(R Z5796 u112 112),Z1167,Z1167⟩,⟨(R u121 Z2117 121),(R Z7134 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2937 121)⟩,⟨⟨Z519,Z5003,Z519,Z519⟩,⟨(R (R Z1444 u91 91) u124 124),Z6206,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2270,(R Z7359 u30 30),Z2270,Z2270⟩,Z3258⟩,⟨⟨Z747,(R Z5234 u93 93),Z747,Z747⟩,⟨Z1763,Z6602,Z1763,Z1763⟩,⟨Z2600,(R Z7672 u64 64),Z2600,Z2600⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5556 u60 60) u93 93) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z6919,Z1984,Z1984⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u4 Z346 4),(R Z4788 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),(R Z5842 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2176,(R Z7167 u46 46),Z2176,Z2176⟩,(R u121 Z2977 121)⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z5048 u60 60) u124 124),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u32 Z1554 32),Z6354,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7396 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3355⟩,⟨⟨(R u65 Z845 65),Z5312,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6666,Z1815,Z1815⟩,⟨Z2649,(R (R Z7696 u30 30) u64 64),Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1115,(R Z5686 u109 109),Z1115,Z1115⟩,⟨Z2018,(R Z6998 u30 30),Z2018,Z2018⟩,(R u120 Z2897 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z4825 u78 78) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z6010,Z1316,Z1316⟩,⟨Z2198,(R Z7252 u30 30),Z2198,Z2198⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z621,(R Z5157 u109 109),Z621,Z621⟩,⟨Z1599,Z6450,Z1599,Z1599⟩,⟨Z2414,(R Z7577 u64 64),Z2414,Z2414⟩,Z3417⟩,⟨⟨Z911,(R Z5383 u112 112),Z911,Z911⟩,⟨(R u68 Z1853 68),Z6722,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R (R Z7737 u30 30) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30984 ok30984)
