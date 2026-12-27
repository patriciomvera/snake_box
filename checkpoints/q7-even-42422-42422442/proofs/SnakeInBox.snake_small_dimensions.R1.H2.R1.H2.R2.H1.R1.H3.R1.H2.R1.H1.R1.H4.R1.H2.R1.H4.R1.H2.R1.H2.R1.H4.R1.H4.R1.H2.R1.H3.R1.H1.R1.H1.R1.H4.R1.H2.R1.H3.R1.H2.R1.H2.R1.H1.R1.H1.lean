import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s27293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616867) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 1071979316256817164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 1310768) (lf 128106595147913) (lf 128106595147913)) (lf 7047028777)) (node (node (lf 756683911430455428) (lf 7084306408210998558736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 122608298541094) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532684431) (lf 11408900138) (lf 131405532684431) (lf 131405532684431)) (lf 16577880243)) (node (node (lf 44533509398543) (lf 105565599039546) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 8560027915313891016712) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827033) (lf 1044949475510779984) (lf 1827033) (lf 1827033)) (lf 2072769)) (node (node (lf 1279072873453092876) (lf 8265060171711282511912) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1126004372998078634) (lf 12751831052) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1827023) (lf 3359055))) (node (node (node (lf 1597587) (lf 13825065027) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 1004417075643023374) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 16375873652) (lf 13758980235) (lf 13758980235)) (lf 16846282987)) (node (node (lf 13624500363) (lf 9298167898639304491024) (lf 13624500363) (lf 13624500363)) (node (lf 4362477613) (lf 127558314950704) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 12348489776) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461493)) (node (node (lf 114909770817677) (lf 138551887888456) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802505339063) (lf 12751798280) (lf 135802505339063) (lf 135802505339063)) (lf 5973385289) (lf 3326221)) (node (node (lf 8191075032088930599054) (lf 9298059833138968330294) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 21475369008) (lf 936836692953399310) (lf 21475369008) (lf 21475369008)) (lf 1876163) (lf 3440993))) (node (node (node (lf 11074117765) (lf 954855485616971816) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 122606687879206) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939107644646129676) (lf 1044925280483147812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906676909)) (node (node (lf 774698310208405636) (lf 109962437656616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 15973638254) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101206733) (lf 8707691962986127622194) (lf 15101206733) (lf 15101206733)) (lf 206715971371064)) (node (node (lf 3556941829) (lf 9297915704756752678942) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558581) (lf 78074720927756) (lf 35737953558581) (lf 35737953558581)) (lf 1810643) (lf 3195173)) (node (node (lf 417827) (lf 9298167931624653324364) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 738678309751390228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693637) (lf 3244397))) (node (node (node (lf 11208417415) (lf 1135030259721961539) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 14161313828) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 828753594659766310) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040960209)) (node (node (lf 113809185431687) (lf 102266661453876) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864371) (lf 7231754255613330292744) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 15973466222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1711436586065756268)) (node (node (lf 10671546503) (lf 9297978760649094119464) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897460) (lf 7231862344203410636812) (lf 105565532897460) (lf 105565532897460)) (lf 6510321741) (lf 3506491)) (node (node (lf 99517413499013) (lf 1071979315988381704) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 114359142055956) (lf 15503794375) (lf 15503794375)) (lf 7449944167) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 11543273516) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 950349690858405902) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 130852622024752) (lf 119310502109321) (lf 119310502109321)) (lf 128108608430249)) (node (node (lf 900812294115631238) (lf 9297915697060171284496) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288686631) (lf 1004403883382341674) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092566125265038) (lf 9002839863767970807850) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679253)) (node (node (lf 44533509398537) (lf 116560715481146) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476296319124) (lf 855775197792616456) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1728711) (lf 3162371)) (node (node (lf 1302559) (lf 8264952087519248678956) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 129751768203276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 193520556802136) (lf 3244369))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 1071979316391034894) (lf 57728186064937) (lf 57728186064937)) (node (lf 1679437) (lf 1071964474192019524) (lf 1679437) (lf 1679437)) (lf 15772246187)) (node (node (lf 3020038157) (lf 100066161770526) (lf 3020038157) (lf 3020038157)) (node (lf 4362477585) (lf 950373882933149752) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 1556528) (lf 123709085573325) (lf 123709085573325)) (lf 1135041812513980596)) (node (node (lf 936836693155233932) (lf 138552156323916) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105015642841239) (lf 129751499767816) (lf 105015642841239) (lf 105015642841239)) (lf 729161) (lf 3293461)) (node (node (lf 8191210140077751713934) (lf 8265006138411358617658) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 93468018163726) (lf 12953575609) (lf 12953575609)) (lf 1892547) (lf 3539297))) (node (node (node (lf 13221798021) (lf 1008905283517022260) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 122607895838776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 8560118002699601379364) (lf 112713566560397) (lf 112713566560397)) (lf 130307497500845)) (node (node (lf 918828891447050372) (lf 123156577386536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619585683) (lf 127558315655272) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085524113) (lf 12752191544) (lf 123709085524113) (lf 123709085524113)) (lf 8389615675)) (node (node (lf 117110136283269) (lf 7084387480700872769566) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 6789068428839538032652) (lf 4362543159) (lf 4362543159)) (lf 1827019) (lf 3162407)) (node (node (lf 1466531) (lf 950340894362599432) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 6789149498030877360148) (lf 112713432342661) (lf 112713432342661)) (lf 15906709733) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 94567664025616) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 1004417077119418404) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 101166210285606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941737)) (node (node (lf 711647915559436422) (lf 113261777895476) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 738678308946083848) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 129755526299716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599029)) (node (node (lf 1269787) (lf 8264979106917989695528) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 828739301008605196) (lf 1531963) (lf 1531963)) (lf 8389369941) (lf 3440961)) (node (node (lf 8412490009117514285188) (lf 1004392886252634124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 90170691289124) (lf 15503777927) (lf 15503777927)) (lf 16577798375) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 1004396184921784334) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 936846589766008882) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1049465172316979368)) (node (node (lf 9597722763) (lf 8264961079325340647440) (lf 9597722763) (lf 9597722763)) (node (lf 7449485351) (lf 1071979318270083114) (lf 7449485351) (lf 7449485351)) (node (lf 53331750412365) (lf 127554758180906) (lf 53331750412365) (lf 53331750412365)) (lf 7852564565)) (node (node (lf 79724190736521) (lf 112163071557696) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 828737101985349640) (lf 1499191) (lf 1499191)) (lf 2023647) (lf 3350935)) (node (node (lf 157232243326990) (lf 7822284277342989189172) (lf 157232243326990) (lf 157232243326990)) (node (lf 105015911309471) (lf 8560172032700990390284) (lf 105015911309471) (lf 105015911309471)) (lf 15101304993) (lf 3473749))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 950360686377500692) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 747687701318516772) (lf 59928820162629) (lf 59928820162629)) (lf 13429788191944845590572)) (node (node (lf 81000834017446539126980612) (lf 116558836432926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1728702) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 15838576688) (lf 14027448521) (lf 14027448521)) (lf 1135041811574325428)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 1044939576282251272) (lf 135802505322663) (lf 135802505322663)) (lf 123159866671304) (lf 3490077)) (node (node (lf 105563922088080) (lf 8265042170506912530496) (lf 105563922088080) (lf 105563922088080)) (node (lf 565315) (lf 97866064740366) (lf 565315) (lf 565315)) (lf 1990851) (lf 3309923))) (node (node (node (lf 2617319431) (lf 918841539252813888) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 116011631378500) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 127554355527716) (lf 114912724033677) (lf 114912724033677)) (lf 909419)) (node (node (lf 43432789811215) (lf 102266124582956) (lf 43432789811215) (lf 43432789811215)) (node (lf 6863008549520194945170) (lf 950373883738456132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745107) (lf 129754720993336) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 954862087049461892) (lf 7822284265248361283614) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 765699906978791436) (lf 3825639465) (lf 3825639465)) (lf 2056403) (lf 3162419)) (node (node (lf 88255274378863047984037892) (lf 1004396184519131144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 9002776801278559600660) (lf 117111747289221) (lf 117111747289221)) (lf 16443613413) (lf 3449251))) (node (node (node (lf 9740205152083120300038) (lf 105562780467216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926672416781) (lf 1071972720797663268) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920481182758551622) (lf 107763280150566) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 130857723298000)) (node (node (lf 927828394321764486) (lf 102266795671606) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716973740197) (lf 936836692550746120) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 130855843250256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980484317)) (node (node (lf 3959676955) (lf 7600923341861002149928) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276715) (lf 6789203536828359393292) (lf 105015911276715) (lf 105015911276715)) (lf 1024093) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 14161117196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 1098968479770247204) (lf 57729796874309) (lf 57729796874309)) (lf 16040911047) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 14161133582) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 13959954512) (lf 1663051) (lf 1663051)) (lf 16040960235)) (node (node (lf 10403045515) (lf 7527136352371890192400) (lf 10403045515) (lf 10403045515)) (node (lf 7449436175) (lf 1728560) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412305) (lf 1098982774092496938) (lf 53331750412305) (lf 53331750412305)) (lf 139104664576213)) (node (node (lf 114908697059465) (lf 138551351017536) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396146674501730326) (lf 1044909887320358920) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 2023575) (lf 3293449)) (node (node (lf 105014166282391) (lf 7822338320538517733428) (lf 105014166282391) (lf 105014166282391)) (node (lf 1581121) (lf 747685508603494414) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282) (lf 3391835))) (node (node (node (lf 10000343173) (lf 1134996726899245086) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 1062965520469164052) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 8560036937906308562980) (lf 59928551661581) (lf 59928551661581)) (lf 15906726061)) (node (node (lf 95117487743109) (lf 98967321215016) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 15570985064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027448465) (lf 936856480001851440) (lf 14027448465) (lf 14027448465)) (lf 7852597305)) (node (node (lf 12013707411) (lf 7527028273677414498334) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 720654015100207116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 614427) (lf 3440927)) (node (node (lf 1008911880453079184) (lf 9298077853035035983936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 114358739402766) (lf 1663171) (lf 1663171)) (lf 7852597349) (lf 3309929))) (node (node (node (lf 13355786375) (lf 1135017065582231587) (lf 13355786375) (lf 13355786375)) (node (lf 1053936882281627786) (lf 1004393987374891044) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 7674728330355460833316) (lf 121509793800333) (lf 121509793800333)) (lf 16040911055)) (node (node (lf 5301854223) (lf 116559775957036) (lf 5301854223) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 1099005866588143720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 8707800052675719594040) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 2080563207) (lf 6863008542915004121128) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719529) (lf 936836692819181580) (lf 106115288719529) (lf 106115288719529)) (lf 2056347) (lf 3359031)) (node (node (lf 95119098552453) (lf 14966390792) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 1098959680723877908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547813) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 6198817656675055681552) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 1004403883113906214) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920480632667160590) (lf 130853024677926) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16577896691)) (node (node (lf 26939175854093) (lf 113261912113206) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 6125057697579801018376) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 130857722298476) (lf 679959) (lf 679959)) (lf 25636585582)) (node (node (lf 12550627475) (lf 7527172394363048755240) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 7231952416195958210572) (lf 138001528610987) (lf 138001528610987)) (lf 14832804045) (lf 3342661)) (node (node (lf 127005875298439) (lf 950373879980359692) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874249) (lf 1071947981517602854) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902) (lf 878307490117713936))))) (node (node (node (node (node (lf 90119) (lf 11274838056) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 950340894765252622) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 12751994928) (lf 128107132035269) (lf 128107132035269)) (lf 13282128667113555558440)) (node (node (lf 900799099506311300) (lf 7379454313390888255504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129753983303820) (lf 1044951123167608870) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092566125297862) (lf 6789203553321033809962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315699)) (node (node (lf 26939175837705) (lf 109963645616186) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 747672308155727880) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 1099009163713740910) (lf 1777863) (lf 1777863)) (lf 16980385985)) (node (node (lf 156136825372692) (lf 9298086847040151207976) (lf 156136825372692) (lf 156136825372692)) (node (lf 1126004372998078618) (lf 107761535320076) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1826975) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1044957718626762766) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 127556100817000) (lf 15772278987) (lf 15772278987)) (lf 16040943819)) (node (node (lf 7453250302387237781643) (lf 92369580261406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 14161428530) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 936849882931986480) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 139104664330421)) (node (node (lf 114909770817673) (lf 113263388508236) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107859607) (lf 107761266884616) (lf 101717107859607) (lf 101717107859607)) (lf 729173) (lf 3522833)) (node (node (lf 8191210140627843104918) (lf 9298086854736732602422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 1071944681774759950) (lf 175926222979120) (lf 175926222979120)) (lf 1876131) (lf 3473761))) (node (node (node (lf 13221601413) (lf 1008898686447255592) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 122606956314666) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082885) (lf 6789203550022498926628) (lf 114912724082885) (lf 114912724082885)) (lf 16980484301)) (node (node (lf 918813498284261508) (lf 112161460944936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816485367955) (lf 15973736558) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556881) (lf 114361155321906) (lf 123709085556881) (lf 123709085556881)) (lf 206715166064696)) (node (node (lf 5704687637) (lf 9297969747952281223198) (lf 5704687637) (lf 5704687637)) (node (lf 31339772813353) (lf 7674485122781442850828) (lf 31339772813353) (lf 31339772813353)) (lf 1810635) (lf 3227941)) (node (node (lf 1351843) (lf 122605076635662) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 10738630676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693605) (lf 3309933))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 14966620196) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 11140464678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958121)) (node (node (lf 113810124972175) (lf 105565196386356) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 720654014831771656) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 16376119412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1711436586065756252)) (node (node (lf 12282224791) (lf 7527109343968265453608) (lf 12282224791) (lf 12282224791)) (node (lf 101717040857256) (lf 91268860657676) (lf 101717040857256) (lf 101717040857256)) (lf 8389402717) (lf 3350935)) (node (node (lf 125906229502117) (lf 950337596096102412) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 129752305074196) (lf 13490512007) (lf 13490512007)) (lf 7047274535) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1004392886386851854) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 134151156957232) (lf 128106595131529) (lf 128106595131529)) (lf 15638241481)) (node (node (lf 900812294115631236) (lf 7084360451406527102992) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288686607) (lf 14161362986) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092016033906830) (lf 12752076842) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679221)) (node (node (lf 10035389073414974177288) (lf 123157785346106) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 8560036922513145774088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2023635) (lf 3285391)) (node (node (lf 1288046537603203086) (lf 8265096202707324796972) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 106115691405495) (lf 130851279847436) (lf 106115691405495) (lf 106115691405495)) (lf 193520556802128) (lf 3375445))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 116009215361044) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 1044949473497514064) (lf 59928820162635) (lf 59928820162635)) (lf 9224444023324234301610)) (node (node (lf 5167521805) (lf 102265185058846) (lf 5167521805) (lf 5167521805)) (node (lf 26941055115281) (lf 1044957721445335096) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448525) (lf 13153894448) (lf 14027448525) (lf 14027448525)) (lf 1135041812513849524)) (node (node (lf 936836693155233928) (lf 116562057658446) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802505322675) (lf 130851011411976) (lf 135802505322675) (lf 135802505322675)) (lf 15101272277) (lf 3375389)) (node (node (lf 106113677910161) (lf 9298023806540972556346) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575585) (lf 828740400520232974) (lf 12953575585) (lf 12953575585)) (lf 1990891) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 1135006073083625524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1728672) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 12752027684) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213631667) (lf 129757338910828) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 107764488110136) (lf 14027399313) (lf 14027399313)) (lf 1007731)) (node (node (lf 98966046916740) (lf 7379562407478526738462) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825655849) (lf 81373255860236) (lf 3825655849) (lf 3825655849)) (lf 2056415) (lf 3457327)) (node (node (lf 1351717) (lf 122606285029384) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 6567806583544469602324) (lf 125908377215173) (lf 125908377215173)) (lf 16443580645) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 98965710602256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 1044951123033391140) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 855785095410679846) (lf 1695823) (lf 1695823)) (lf 15906709713)) (node (node (lf 7600770206283894702214) (lf 116560312827956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864357) (lf 87970057420808) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 130855037943876) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980599021)) (node (node (lf 253979) (lf 9297996775047603634216) (lf 253979) (lf 253979)) (node (lf 1414197357163462682) (lf 9395634188) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 761941) (lf 3506497)) (node (node (lf 8412526037914533249156) (lf 950350790235832332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 11007164452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257863) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 122605076348942) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 12349341752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227)) (node (node (lf 10403029131) (lf 9297978747454954586128) (lf 10403029131) (lf 10403029131)) (node (lf 7449485327) (lf 116010825220144) (lf 7449485327) (lf 7449485327)) (node (lf 44535523155985) (lf 129753781469226) (lf 44535523155985) (lf 44535523155985)) (lf 7852564533)) (node (node (lf 88520417992845) (lf 113262583201856) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796967) (lf 9127198728) (lf 31339772796967) (lf 31339772796967)) (lf 1826967) (lf 3178761)) (node (node (lf 88521357615247) (lf 9298023803242437673012) (lf 88521357615247) (lf 88521357615247)) (node (lf 105565935583414) (lf 8560226075896518934540) (lf 105565935583414) (lf 105565935583414)) (lf 15101272225) (lf 3490133))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 14161182740) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 6789149506826970382372) (lf 44535388872717) (lf 44535388872717)) (lf 13429720636300764741676)) (node (node (lf 95117487743115) (lf 123155906297886) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 1827006) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 15972810800) (lf 114912858284177) (lf 114912858284177)) (lf 16577880247)) (node (node (lf 3422740499) (lf 138552693194836) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 7674728314962298044424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1007709) (lf 3522845)) (node (node (lf 123156108132496) (lf 9298059838636526469184) (lf 123156108132496) (lf 123156108132496)) (node (lf 614467) (lf 101164599672846) (lf 614467) (lf 614467)) (lf 1990819) (lf 3342691))) (node (node (node (lf 9597689991) (lf 954870336271843392) (lf 9597689991) (lf 9597689991)) (node (lf 129205167022219) (lf 127558315409512) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510062301325) (lf 129753378816036) (lf 121510062301325) (lf 121510062301325)) (lf 909415)) (node (node (lf 5301739535) (lf 105564659515436) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 1062965523690389572) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728707) (lf 134152767569976) (lf 1728707) (lf 1728707)) (lf 16980599019)) (node (node (lf 116560313360516) (lf 8265006123018195828766) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362543145) (lf 87970325856268) (lf 4362543145) (lf 4362543145)) (lf 1728667) (lf 3277107)) (node (node (lf 88255274414891845003001860) (lf 122604673695752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 801722100888240148) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676933) (lf 3506553))) (node (node (node (lf 9740205152083120300036) (lf 116557896908816) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 1071979317867429924) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322785372643846045710) (lf 114360350015526) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1990771)) (node (node (lf 927828394254614662) (lf 105565330604086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973740181) (lf 1044923083607834632) (lf 101716973740181) (lf 101716973740181)) (node (lf 729159) (lf 134154378182736) (lf 729159) (lf 729159)) (lf 1139548161054703836)) (node (node (lf 10671579283) (lf 7822284270745919422504) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 97865930522636) (lf 105015911276699) (lf 105015911276699)) (lf 15101305045) (lf 3195205)) (node (node (lf 100616656707719) (lf 14966423564) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 91270202916902) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 14966439950) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 15570567272) (lf 5302231115) (lf 5302231115)) (lf 16846266603)) (node (node (lf 11476787339) (lf 7600923328666862616592) (lf 11476787339) (lf 11476787339)) (node (lf 7449403407) (lf 1826864) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395977) (lf 828760191729549360) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576181)) (node (node (lf 114909770817679) (lf 112163608428616) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091763) (lf 101164197019656) (lf 105015777091763) (lf 105015777091763)) (lf 9076798002143725928598) (lf 3326217)) (node (node (lf 105014166282383) (lf 9298086853637220974644) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926222979120) (lf 87970460073998) (lf 175926222979120) (lf 175926222979120)) (lf 1892581) (lf 3318163))) (node (node (node (lf 11074084997) (lf 1135014319085289502) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 1071972719723921428) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 93469494558756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029)) (node (node (lf 112709673787525) (lf 100066832859176) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 15571083368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556937) (lf 1044942872669356080) (lf 123709085556937) (lf 123709085556937)) (lf 7047159865)) (node (node (lf 12013756563) (lf 7600815249972386922526) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 6124958620587021942796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1007643) (lf 3490079)) (node (node (lf 123158188531856) (lf 9298086860234290741312) (lf 123158188531856) (lf 123158188531856)) (node (lf 1613893) (lf 129751902421006) (lf 1613893) (lf 1613893)) (lf 7047258181) (lf 3342697))) (node (node (node (lf 10134610055) (lf 1135017065582231619) (lf 10134610055) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 1004396186398179364) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 8560172045895129923620) (lf 130305886822541) (lf 130305886822541)) (lf 131407344877774)) (node (node (lf 87420906365067) (lf 123156845821996) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 5239505895649074839560) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 13960200272) (lf 51132995510293) (lf 51132995510293)) (lf 1135045111048913082)) (node (node (lf 3691241495) (lf 7527091329569755938856) (lf 3691241495) (lf 3691241495)) (node (lf 106115288703145) (lf 1071944681640542220) (lf 106115288703145) (lf 106115288703145)) (lf 9224371956932425629850) (lf 3424567)) (node (node (lf 125905692598437) (lf 116011228528648) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 97866467393556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369543845) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 7084261372214724771856) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 14161330214) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717255) (lf 7674728331454972461094) (lf 131405532717255) (lf 131405532717255)) (lf 16846332147)) (node (node (lf 44531361898509) (lf 116560447045686) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 738665108900970504) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 134156257230956) (lf 581655) (lf 581655)) (lf 3129454)) (node (node (lf 12550627467) (lf 7600959370658021179432) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 7674674273965792755724) (lf 102816351084699) (lf 102816351084699)) (lf 16980353237) (lf 3375433)) (node (node (lf 819747502366670982) (lf 1004417075508805644) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135164195684672269221896) (lf 93469226172458) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1908841) (lf 10603487262))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11543085091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 116009215311886) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 114359947362352) (lf 114912455598217) (lf 114912455598217)) (lf 15638257865)) (node (node (lf 7379454313395251101828) (lf 7600815242275805528080) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062944631225090188) (lf 1044957720237375526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 9002812842170206535722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9224480056519836713138)) (node (node (lf 44531361882121) (lf 112162668904506) (lf 44531361882121) (lf 44531361882121)) (node (lf 828761849185206420) (lf 6789149491433807593480) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023641) (lf 8781587035567761784900) (lf 2023641) (lf 2023641)) (lf 1843393)) (node (node (lf 156136825372684) (lf 9298113868637915480104) (lf 156136825372684) (lf 156136825372684)) (node (lf 1126004372998013082) (lf 114358605185036) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843297) (lf 3539279))) (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1062972117136277518) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 129755124072556) (lf 13893197963) (lf 13893197963)) (lf 16040943787)) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 14161477688) (lf 4362477609) (lf 4362477609)) (node (lf 12396644407632368042000) (lf 1044936275599491120) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 134705544077493)) (node (node (lf 7674566190327676371080) (lf 116561923440716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 114358336749576) (lf 135802102669479) (lf 135802102669479)) (lf 6510288969) (lf 3178773)) (node (node (lf 8191210140627843104910) (lf 9298167919530025418806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926222979120) (lf 90169483231246) (lf 175926222979120) (lf 175926222979120)) (lf 1925351) (lf 3490145))) (node (node (node (lf 11074183301) (lf 1134999473396146216) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 14161281072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 97867541135396) (lf 114912724082829) (lf 114912724082829)) (lf 16980484269)) (node (node (lf 7527046280383705464964) (lf 113260972589096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133603213615283) (lf 16376291444) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432081) (lf 129754318340146) (lf 14027432081) (lf 14027432081)) (lf 2056315)) (node (node (lf 10182981059645083369476) (lf 8264961087021922041886) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825655861) (lf 8781289767206029213708) (lf 3825655861) (lf 3825655861)) (lf 2056413) (lf 3309861)) (node (node (lf 1368227) (lf 1004379691844468744) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1071944682177413140) (lf 117111747322053) (lf 117111747322053)) (lf 7852564517) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 86871082516496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 116011228758052) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 104464745103398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040927441)) (node (node (lf 113810124955787) (lf 109963242962996) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412517) (lf 639585917098639368) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 114362363281476) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065690716)) (node (node (lf 12282159239) (lf 7600896320263237877800) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897448) (lf 8781397853597086302220) (lf 105565532897448) (lf 105565532897448)) (lf 794717) (lf 3375425)) (node (node (lf 6641602578041397330052) (lf 1004380791624548364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 134150351650836) (lf 15503843527) (lf 15503843527)) (lf 7449927719) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 950350790370050062) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 828760198708920370) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241449)) (node (node (lf 1006739467) (lf 8264952072126085890064) (lf 1006739467) (lf 1006739467)) (node (lf 7449485355) (lf 14966669354) (lf 7449485355) (lf 7449485355)) (node (lf 1712209) (lf 107763548586026) (lf 1712209) (lf 1712209)) (lf 8389566549)) (node (node (lf 10035389090457605750796) (lf 138550948364346) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098977826827436180) (lf 93467615510536) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1728663) (lf 3293443)) (node (node (lf 157232243359766) (lf 9298113870836938735660) (lf 157232243359766) (lf 157232243359766)) (node (lf 106115691405471) (lf 134149814779916) (lf 106115691405471) (lf 106115691405471)) (lf 193520556769360) (lf 3391829))) (node (node (node (lf 2483134469) (lf 16912449571) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 950349691261059092) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 1098992669026058320) (lf 59928551710789) (lf 59928551710789)) (lf 1941613)) (node (node (lf 5167489029) (lf 105563719991326) (lf 5167489029) (lf 5167489029)) (node (lf 35737416605713) (lf 1071972722139840568) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858316945) (lf 13959299120) (lf 114912858316945) (lf 114912858316945)) (lf 1103514964915290292)) (node (node (lf 936836693155217544) (lf 123159127523406) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135801968418983) (lf 882809989696618504) (lf 135801968418983) (lf 135801968418983)) (lf 14564368585) (lf 3391773)) (node (node (lf 123705863954577) (lf 7527172407557188288576) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953526433) (lf 9529851918) (lf 12953526433) (lf 12953526433)) (lf 1925315) (lf 3195235))) (node (node (node (lf 1105927) (lf 1135014320695902262) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 1826976) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 107763145932836) (lf 121510062301381) (lf 121510062301381)) (lf 9298226494919463764140)) (node (node (lf 1171471) (lf 98967589650476) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 130856045232238) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206673) (lf 114361557975096) (lf 15101206673) (lf 15101206673)) (lf 1007723)) (node (node (lf 116558232961156) (lf 7527136360068471586846) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953542185) (lf 9002677717688710758412) (lf 35737953542185) (lf 35737953542185)) (lf 1826971) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 1004392885984198664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 6789167512429386874900) (lf 117111478853765) (lf 117111478853765)) (lf 15638241477) (lf 3408249))) (node (node (node (lf 79791760605864921497911300) (lf 100065222246416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1044957720103157796) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 8560118003799113007142) (lf 44535523139599) (lf 44535523139599)) (lf 1941713)) (node (node (lf 927820697673220230) (lf 123157382692916) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864341) (lf 828750301493657608) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 127557308317776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549869)) (node (node (lf 483355) (lf 7379562412976084877352) (lf 483355) (lf 483355)) (node (lf 1414197357163397146) (lf 104463000272908) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 8389369933) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 1004393985764278284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 882795697656070180) (lf 1646665) (lf 1646665)) (lf 15638257831) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 950360685974847502) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 1556640) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976939)) (node (node (lf 11476770955) (lf 9297996761853464100880) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 122607894986800) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412361) (lf 130853293113386) (lf 53331750412361) (lf 53331750412361)) (lf 7852433461)) (node (node (lf 114908697059469) (lf 116561118134336) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 104462731837448) (lf 30239992635415) (lf 30239992635415)) (lf 2023623) (lf 3211529)) (node (node (lf 105014166282395) (lf 7822320306140008218676) (lf 105014166282395) (lf 105014166282395)) (node (lf 105565935583390) (lf 6789068429939049660430) (lf 105565935583390) (lf 105565935583390)) (lf 15101206689) (lf 3539285))) (node (node (node (lf 4630814725) (lf 864780749256523806) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 950367283447365652) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625501773) (lf 91270471270436) (lf 59929625501773) (lf 59929625501773)) (lf 16980484331)) (node (node (lf 112709673787531) (lf 138549069316126) (lf 112709673787531) (lf 112709673787531)) (node (lf 92484965266054652776169490) (lf 14161576004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101206735) (lf 16375513136) (lf 15101206735) (lf 15101206735)) (lf 16577781943)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8560172030501967134728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761883) (lf 3359007)) (node (node (lf 123158188531870) (lf 7600977398250670227520) (lf 123158188531870) (lf 123158188531870)) (node (lf 1614019) (lf 7674674275065304383502) (lf 1614019) (lf 1614019)) (lf 8929278100447367282850) (lf 3211625))) (node (node (node (lf 10134560903) (lf 1008913531800387648) (lf 10134560903) (lf 10134560903)) (node (lf 837764100167843978) (lf 130856850292846) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 130852890460196) (lf 130306155323533) (lf 130306155323533)) (lf 909391)) (node (node (lf 2080497675) (lf 109962706092076) (lf 2080497675) (lf 2080497675)) (node (lf 8929043885775664726162) (lf 1062965524495695952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 7674728341350577111096) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 1237015) (lf 9298023791147809767454) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 828750301762093068) (lf 106115288719541) (lf 106115288719541)) (lf 2056395) (lf 3309875)) (node (node (lf 88255274414894044026257412) (lf 1004403881100640264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 828743699055116308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676901) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 1004396186532397094) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182758551566) (lf 127554489745446) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7852679219)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 1071944681372106760) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 129757942218856) (lf 729111) (lf 729111)) (lf 25636585582)) (node (node (lf 10671579275) (lf 8265006128515753967656) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610995) (lf 9002812825677532119052) (lf 138001528610995) (lf 138001528610995)) (lf 15101305037) (lf 3227973)) (node (node (lf 127005875314855) (lf 122608298328076) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166948361) (lf 828753601639153702) (lf 48933166948361) (lf 48933166948361)) (lf 16577781927) (lf 13087408144)))) (node (node (node (node (lf 1597579) (lf 13690830883) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 116011228577806) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 15839002732) (lf 13893214411) (lf 13893214411)) (lf 15906726091)) (node (node (lf 13624270987) (lf 9298023783451228373008) (lf 13624270987) (lf 13624270987)) (node (lf 1360147563424301070) (lf 14161526832) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 44535388905489) (lf 11945787440) (lf 44535388905489) (lf 44535388905489)) (lf 134706483601589)) (node (node (lf 88520417976457) (lf 116561655005256) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 855785093397413896) (lf 101717107957927) (lf 101717107957927)) (lf 1777753) (lf 3244301)) (node (node (lf 87421577519247) (lf 9298167918430513791028) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926222979120) (lf 10738581518) (lf 175926222979120) (lf 175926222979120)) (lf 1925349) (lf 3375457))) (node (node (node (lf 13221568645) (lf 864783498371137576) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 122606553661476) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 828752495148138532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980484325)) (node (node (lf 112711552868493) (lf 102265856147496) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619602099) (lf 15839420524) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 1044949469739221040) (lf 14027432137) (lf 14027432137)) (lf 206715971502168)) (node (node (lf 7748434236364146507923) (lf 7822176178857304195102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 639588116121894924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12765696388744587329562) (lf 3522847)) (node (node (lf 303139) (lf 8265096213702441074752) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 130851414065166) (lf 46734412161093) (lf 46734412161093)) (lf 7047258149) (lf 3178861))) (node (node (node (lf 11208351879) (lf 1008918479804039244) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 122606552743972) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 8560226089090658467876) (lf 130306960629901) (lf 130306960629901)) (lf 16040960233)) (node (node (lf 113809185431691) (lf 138550008840236) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579237) (lf 630578717843881992) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 15570813032) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 10671546515) (lf 7600878305864728363048) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992488) (lf 1098966279404814348) (lf 864792845495992488) (lf 864792845495992488)) (lf 1810525) (lf 3359035)) (node (node (lf 99517145063557) (lf 122608298295304) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 101165002326036) (lf 5302198343) (lf 5302198343)) (lf 9003074085041038983332) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 6715371526736136437776) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119165653132) (lf 14966636582) (lf 95119165653132) (lf 95119165653132)) (node (lf 113813078204559) (lf 8560172046994641551398) (lf 113813078204559) (lf 113813078204559)) (lf 16443662515)) (node (node (lf 26939175854089) (lf 123157516910646) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 90169080578056) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540279456575832086) (lf 936856487383924804) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 25636585582)) (node (node (lf 837756402512576650) (lf 8265042157312772997160) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001260109995) (lf 8707691942095406694412) (lf 138001260109995) (lf 138001260109995)) (lf 16980353229) (lf 3391821)) (node (node (lf 1035927981128999074) (lf 1044957718492545036) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147973) (lf 11409817642) (lf 128106595147973) (lf 128106595147973)) (lf 7047274569) (lf 10603749406))))) (node (node (node (node (node (lf 1106053) (lf 11544059948) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 122606285078542) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 127554087092272) (lf 128107668906181) (lf 128107668906181)) (lf 15638257833)) (node (node (lf 900812293645844612) (lf 8264898028930557345808) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129753983254668) (lf 1071972720931880998) (lf 129753983254668) (lf 129753983254668)) (node (lf 8781650092566125297806) (lf 101166478721066) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157)) (node (node (lf 44533509398541) (lf 113262180548666) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098979476296319140) (lf 91268592222216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777815) (lf 8781695121958818873412) (lf 1777815) (lf 1777815)) (lf 16913268928)) (node (node (lf 156136825323532) (lf 9298167911833444024360) (lf 156136825323532) (lf 156136825323532)) (node (lf 1126002723126591642) (lf 127552744914956) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1585320401323098192) (lf 3211601))) (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 1071972719321268238) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634004080183119200394) (lf 936856485370658884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155)) (node (node (lf 5167489035) (lf 98966650126366) (lf 5167489035) (lf 5167489035)) (node (lf 3288670225) (lf 14966784056) (lf 3288670225) (lf 3288670225)) (node (lf 114912858317001) (lf 1098979471933243440) (lf 114912858317001) (lf 114912858317001)) (lf 1135041812513980628)) (node (node (lf 936828446616682632) (lf 123158993305676) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642841255) (lf 127552476479496) (lf 105015642841255) (lf 105015642841255)) (lf 794713) (lf 3227925)) (node (node (lf 8191210140627843072142) (lf 7822284280641524072506) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691389089) (lf 91268994875406) (lf 106115691389089) (lf 106115691389089)) (lf 1990887) (lf 3514795))) (node (node (node (lf 13221666949) (lf 810742501865848876) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 14966587440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 101166076067876) (lf 130305886871749) (lf 130305886871749)) (lf 15906480301)) (node (node (lf 918828891648401546) (lf 116559507521576) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602810945683) (lf 122609506697296) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101206729) (lf 134152364916786) (lf 15101206729) (lf 15101206729)) (lf 1024123)) (node (node (lf 117110136283283) (lf 9297978755151535980574) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 6567707499954620760076) (lf 35737953558569) (lf 35737953558569)) (lf 1810587) (lf 3326245)) (node (node (lf 1400995) (lf 1004380791356112904) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 90169885884436) (lf 125907840344261) (lf 125907840344261)) (lf 6778560549) (lf 3482023))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 122608298524708) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1044926379994775590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958097)) (node (node (lf 113810124955783) (lf 112162266251316) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 78074452492296) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 127556503011396) (lf 134704470204565) (lf 134704470204565)) (lf 1711436585663037532)) (node (node (lf 819742003734659206) (lf 7822257249148155150376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565532881064) (lf 93467883945996) (lf 105565532881064) (lf 105565532881064)) (lf 6241820749) (lf 3408193)) (node (node (lf 8412526040113757855906) (lf 122606285062156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165191) (lf 765702107344224292) (lf 13893165191) (lf 13893165191)) (lf 16040927463) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 1004393985898496014) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 11946688562) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638012073)) (node (node (lf 2885787659) (lf 9297969740255699828752) (lf 2885787659) (lf 2885787659)) (node (lf 3288653839) (lf 122608298573866) (lf 3288653839) (lf 3288653839)) (node (lf 44535523156041) (lf 114360618450986) (lf 44535523156041) (lf 44535523156041)) (lf 8389566517)) (node (node (lf 10035389090457605734408) (lf 109964048269376) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098979476296204436) (lf 855777396815904776) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1827015) (lf 3318163)) (node (node (lf 157232243359758) (lf 7084387492795500675124) (lf 157232243359758) (lf 157232243359758)) (node (lf 106115691372703) (lf 7674728317161321299980) (lf 106115691372703) (lf 106115691372703)) (lf 15101305049) (lf 3424597))) (node (node (node (lf 4630618117) (lf 16912769148) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 950350790772703252) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 1099009161700474990) (lf 59928551710733) (lf 59928551710733)) (lf 68726792233005)) (node (node (lf 5167751181) (lf 112160789856286) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132547092496) (lf 1071979319209607224) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573321) (lf 15570108464) (lf 123709085573321) (lf 123709085573321)) (lf 9298262528114529304756)) (node (node (lf 1543675923) (lf 138552290541646) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 936853185225162760) (lf 105015642742935) (lf 105015642742935)) (lf 15101272265) (lf 3440925)) (node (node (lf 123708011454623) (lf 7822320312737077985344) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624272032) (lf 936826793187737614) (lf 106115624272032) (lf 106115624272032)) (lf 1925283) (lf 3260771))) (node (node (node (lf 1006706695) (lf 900827140743299136) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 14966833312) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323589) (lf 114360215797796) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 2080514063) (lf 100067101294636) (lf 2080514063) (lf 2080514063)) (node (lf 133603213598867) (lf 130856850538606) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 127555697705016) (lf 696403) (lf 696403)) (lf 1007675)) (node (node (lf 116560313360530) (lf 7600923336363444011038) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362543157) (lf 738678309214519308) (lf 4362543157) (lf 4362543157)) (lf 1728715) (lf 3244337)) (node (node (lf 88255274414894044227608610) (lf 1004393985495842824) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 93468420816916) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 3424633))) (node (node (node (lf 9740205152082650513412) (lf 102264245534736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 1062965521542905892) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806735) (lf 12752044070) (lf 61028331806735) (lf 61028331806735)) (lf 1908945)) (node (node (lf 927828394321764490) (lf 138550545711156) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987297813) (lf 10738532360) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 129756331606096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980549853)) (node (node (lf 2080595987) (lf 7527136365566029725736) (lf 2080595987) (lf 2080595987)) (node (lf 11585104749883086422042) (lf 936825693676109836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 761933) (lf 3547567)) (node (node (lf 3691323431) (lf 116007872364556) (lf 3691323431) (lf 3691323431)) (node (lf 40136939708425) (lf 1044925284241702948) (lf 40136939708425) (lf 40136939708425)) (lf 16577847527) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 1004403881503293454) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 13154648132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763)) (node (node (lf 13624254603) (lf 7379562399781945344016) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 679984) (lf 7449436199) (lf 7449436199)) (node (lf 44535523123217) (lf 134151828045866) (lf 44535523123217) (lf 44535523123217)) (lf 68727329169461)) (node (node (lf 88520417992841) (lf 123158187999296) (lf 88520417992841) (lf 88520417992841)) (node (lf 1396146674501828646) (lf 882780298319101960) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 1630359) (lf 3227913)) (node (node (lf 88521357582479) (lf 9298059832039456702516) (lf 88521357582479) (lf 88521357582479)) (node (lf 105565935550622) (lf 81373390077966) (lf 105565935550622) (lf 105565935550622)) (lf 8302034753247350751392) (lf 3490135))) (node (node (node (lf 9463472261) (lf 878307491057238046) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 1044951121959649300) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 7674593222366639472676) (lf 59928820162573) (lf 59928820162573)) (lf 15906726093)) (node (node (lf 112711552835723) (lf 94569274638376) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031319406406334308386) (lf 14161674320) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573265) (lf 134153170223152) (lf 123709085573265) (lf 123709085573265)) (lf 135805928259766)) (node (node (lf 10403094675) (lf 6862945487022662680606) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8560226073697495678984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1007691) (lf 3408159)) (node (node (lf 1008911880453079184) (lf 8265060184905422045248) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630403) (lf 12751847438) (lf 1630403) (lf 1630403)) (lf 7315726437) (lf 3228009))) (node (node (node (lf 11208302727) (lf 1135014321366990912) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204834) (lf 134154579869812) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960629957) (lf 134151425392676) (lf 130306960629957) (lf 130306960629957)) (lf 16040943823)) (node (node (lf 2080497671) (lf 113261241024556) (lf 2080497671) (lf 2080497671)) (node (lf 8929061900174174208146) (lf 1071984269629177960) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 8707746009480191049784) (lf 1728659) (lf 1728659)) (lf 16846315707)) (node (node (lf 2080563219) (lf 9298086841542593069086) (lf 2080563219) (lf 2080563219)) (node (lf 101717107974313) (lf 10738565132) (lf 101717107974313) (lf 101717107974313)) (lf 1663131) (lf 3326259)) (node (node (lf 99517413531813) (lf 14161084424) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 9932505108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547845) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 138548129792016) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 122606686961702) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920481182758518798) (lf 129753513033766) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8255332403)) (node (node (lf 9346855575561) (lf 112162400469046) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 1098966279136378888) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 130857453863016) (lf 680007) (lf 680007)) (lf 3129466)) (node (node (lf 12550660251) (lf 9298023796645367906344) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 101164465455116) (lf 105015911211163) (lf 105015911211163)) (lf 16980386013) (lf 3293509)) (node (node (lf 127004935774343) (lf 950367282910494732) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 11141382182) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959) (lf 756694357259911184)))) (node (node (node (node (lf 1335443) (lf 13825064995) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 1004410478573158414) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 15973220462) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 11476885643) (lf 9298077826646756917264) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 14966833200) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395921) (lf 1098976173398310960) (lf 53331750395921) (lf 53331750395921)) (lf 139104664461525)) (node (node (lf 114908697043081) (lf 123158724870216) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091751) (lf 8560117987306438590472) (lf 105015777091751) (lf 105015777091751)) (lf 6510288981) (lf 3293453)) (node (node (lf 105014032031887) (lf 8265006136212335362102) (lf 105014032031887) (lf 105014032031887)) (node (lf 21475369016) (lf 104464343220238) (lf 21475369016) (lf 21475369016)) (lf 1990885) (lf 3408225))) (node (node (node (lf 10000375941) (lf 900812295390167080) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 116009618112550) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 11006246948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906676941)) (node (node (lf 112711552835717) (lf 105564391079976) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617462112403) (lf 15839518828) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724066449) (lf 101167015591986) (lf 114912724066449) (lf 114912724066449)) (lf 206715971502136)) (node (node (lf 1220629) (lf 8264898036627138740254) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 6789041407241773760524) (lf 1515577) (lf 1515577)) (lf 1827037) (lf 3178789)) (node (node (lf 319523) (lf 9298113881832055013440) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 134149948997646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852630117) (lf 3195245))) (node (node (node (lf 13355835527) (lf 1135030259721961507) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1004403882979688484) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 93469628776486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958125)) (node (node (lf 87420906365063) (lf 100067638165556) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 76974940848136) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 15839248492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347548)) (node (node (lf 12282159251) (lf 8264961092519480180776) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992488) (lf 90169349013516) (lf 864792845495992488) (lf 864792845495992488)) (lf 6510321749) (lf 3391803)) (node (node (lf 125906229469349) (lf 1044957718224109576) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 107762072190996) (lf 13893181639) (lf 13893181639)) (lf 1892455) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 6862945479326081286160) (lf 110512261177481) (lf 110512261177481)) (node (lf 129753983303844) (lf 116011228774438) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405532717199) (lf 8560226090190170095654) (lf 131405532717199) (lf 131405532717199)) (lf 16846348531)) (node (node (lf 44531361898505) (lf 138550679928886) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 7231862342004387381256) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 1044942878441013316) (lf 1777875) (lf 1777875)) (lf 2072801)) (node (node (lf 156132396138508) (lf 7822338313941447966760) (lf 156132396138508) (lf 156132396138508)) (node (lf 855786745484361882) (lf 9002839847275296391180) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843423) (lf 3457357)) (node (node (lf 1035920284480454790) (lf 1062965519932293132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 101165807632432) (lf 110514274869385) (lf 110514274869385)) (lf 7047258185) (lf 13087522846))))))
set_option maxRecDepth 524288 in
private def p27293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa40678e219c420e82748ce630d8139be2b88e6e9d0f1b1c7434e8f8a4e39f2746ce8b06121a7435285b49d1705240a380229d13160c0b1817703513a1e3478d389d0b145c28a83369d0715ec3794e81883a156a73fc69f0d3216d273ec5630d8e381a19ac7df0f990cce1998519066939ee39887a70fc539e63648e778d1e1b8a690cd21031939d61aa83ae9ce715142a383829ce3133c34684e289db134435184ec9bdf160c6f74dd9831a37641d14e6f8d1e378a736cdd7074139ae0c2818f01f20e82734c13f03051f96725879d0fce1f94733c6cf0ded399605581849c13151c29f8e089cc735043e64d398a4e158c69c4e618fbe1d7a3acc7e70eb1397e6f987ca9cbb37dc1d14e5b8a761bda72cc6870d81395e3e887a10b111db63b7876c9cab1fb43c1c7c70f05394e32184c508c9393e0b58e4e9ca305ac2938e4f8aca1cd62c4879d0fce1cd46894e4d86923772725c5271c9315942c44e478d9e381a6fcc5651bf1391618b831902660aea721c4cd1ad10ace159836a9c831a346ea4e3f857a0c2271ec4d50ab538ee25c84889c031b1c37b4c27877a309a6e9c1831ba6380271bc5831c6d38e63638d211a2538de1c68d169b7f13446df473d8ede1cf23d2c79d0f4a1f9c3d3875d0fca1dac1b686f9051a0e8271ac7d10eb5376e6ed818c9c671f7c3ee86e49c631b1c6f64e2f8d9e37b26ebcdd70fc9383670687349c5b00fc0a58019019138ae14c8cb29c53038c2424e2789a215e42764e2589a213b2711c3c509d138863b5873b031d387e05281849c3b13442744e1b8f4e1e92168c13905a137e66fc85889c3305b40c14e1782c2022e1f1851a81130224003808a9c2b0aa41d0472f899e1cba709c2bd06fd384636486e29c1f0af41c14e0d8fce1e72705c583071e38260b181a29c0f1624702c79d1c071f9c700c7e50ded37fe2b88de29bfb05d406d81a09bf734546fcc39f1bef1e943d3876a9beb04fc182478d9bca1e326f9c7e70fc937c615e83369bdf0e440b18d169bdb1bdc3f287e70eca0e7a6f5c3df08291f863ef87dc8f1f1f8427187d10f1d37a62b584cf0a3e138c6a18d149bcf1f746f2c7df0fd1378e3638de19baa1f743ef87e90ded1cbe271878f0fa21cbc0c14d398dc6162469c87dc8e771e9c39d472d8fbe1cb26efc7a50f4e1f4a6eecd191bb70e7c6ecc7351baf1f9c3b24dd58d8e1b8a6e9c7e70e5535a62bf8d6883a300d40e84dd18af20f142754d2d884a34b23a4c0951ad51c4e03687490fae1c4a6e7c5f70bea146a6cdc1c50bee366a6e6c03f0191372e04a80c087fb17341fe86109b93187c04a827904b5361e6c387409b2f17b46cb40cb813e156a063c0c70012032a234c5f30c4a11a41014dc78c3e095a6e2c5e90d020cac35b4dc38bae1aa26e0c0e900b6146a6dfc57309d936f604d82589b770ec421c83c29b73156c6878449019136de00380e89b6b072417a867d05a91dde3cd87769b6703246d8c44b08ba156a6d7c3e1082936b609c8dab807e052a6d4c5e90b69369e1f180229b4b0ec426e83c09b4707242d285ab0406004c16c4da18392004400c82030b4e0b62318c6150c61367e296851a9b3b18e42da4d9b80c608023dbc7c90f6d36660bd81790045365e02e82028e131c240024d9580ba09642d282029b2705e41c147278c4e156a1edc3b508b60f6a38ec7270f921c726c8c52d09d9363e22b84470ab51d463eb87508f7b155423247ab8c2a178431885990f7a1f5c3d54d8d876a0f6a6c5c0630a35362602e81fe9b0f1f643a647c583f607f400885a504b91c4638887c49b0b1f5c3a44d83838601242ed81ea9b03166438887b29aff0edc02f84810be20faa6bec61b0c3a156a0fcc5b5004607e42da80230d6a059419d4d7b8386176433e81ed00160b526bcc007001207fc2d282588ea7187c12c470b8e161d4a6bbc3b50092176c1eb4729876a01242ed83d88e1f0514387872888d3004412c446388d2150c2314d758842119238fc79b0e3d1dd63e487749ae719f416b4d71838601242ed81e89adf1f043a1c7c90e8535b631480a104b535ae31282589ad315cc295859681e31f9c39a40ef81de00440784d6785ea359618d8360962b0d4c1a488ba961f0d2c4794b09961e2c241448b149ac719f42e586a69ac3026c30f825c9abf17cc30c865a9abb1b0c6adc3a30f9e1f443b44d598afe14bc26485969aaf15fc268852b0a35355610982071601354e2bf84a9083a1212697c5811a5d0ff620383fd0a35354631382589a9f146c2ad8d4d8cfe1ada6a5c3871a931b6436b85b49a8f34740d48d4582ea008a20bc3e107c6080a208c4170a061042311c6230c42156a6a1c79f1a831f7c3c64d3f82ea028a69ec5650302161c69dc72d1a731f7c3cf443d883610f269bc425091534d630784149a6716041ef841d094e1212698c57f095e34be1ef84889a5b0f7c2bf84af090934ae36a86f29a53107422f4d2796062c4410b8b189a4b189412e4d2382e21b3c0c78d218dee347e39d87a70fdd0dae0b6836a8f0f18a42ad43818ee61f643c3437f870215641bf4d1d82ba05cc0d44d1b869e0e7a68cc16b1a25345e0bb81a29a2b147c2af85889a27056c0c64d118ac2127c21e4d0f8126025c2ad4d0d82720b52685c1bd03a12d865b0802d004e2b825b0cb61004a2bfa684c03f0185) (ReplayFast.packedGroup 6 0x395a7c2cd3b0b113e0e70d85889f0319ec3544f7f812203027bec3450d813dee3cd86c09ef31e747bbcdf31c013dd628a84149ee70f7c2414efb8e5a1f8477d4f718d0e1af221fc537087d3dbe0b581829edb010c1ea4f6b8aae119270bc3dd1c2d3da61ec85d308c93d9e02e82029a5312ac6944f658f361af27b1c2cb0d093d862ed8d8c8f471e0c3d14f5f82e2344a7aec05704853d6e02183d69eb31e4c36f4f579e0211c27aacd4704913d4e04880c49ea312c478a4f4f83ea1ad42fc4f4d807a020a7a5c05301053d26041808b8026052a02dc05b01153d1e3638f0a9e8b1b4c2ad4f4388aa0312757c6871d5d3d0601e803708c53cfe22f804307b13cf601f80c09e77107c2da4f378f0237cc79b4e919d421a547484f398d660b043424f3788e23cd629b86f49e6716d4798c4230cae120a797c7e90fc23bb2796c177057a3a241c1837f0db236f2795c6330f5b1eb43da4f298bf619c2793c6c70de93c960bb81a89e4700e40414f218032052a78fc03708c13c762d386a69df3057c77c4f1b813635aa785cf0b0ded3c6626e86bc9e2f195437d447f8c4611fc2134f1587be1212789c3dd08e51e5e3cb87b49e23141c0d44f0f883e156a786c09101911f660b287d89e171fbc39d81909e1337cc37d4f078abe1a3468a8f059a86137a781c5650b12062e0b5879d01e2062a3c8cdf30de91dfe3bf87909e03395437c4eff82ba008a77ec1a102ee0e4a77dcea50dc53be615f813c9def175c1eb46b1883a120a355c6b10b3e1aaa77ac68d0ad23a442714ef39a16361e6c382ae9de3057409e4eef800a1e62776c5711c213bae04a80c89d6b01242ed81ec9c7703c43ce858c9c2f106c2384dc7857a0cca6ddc04707ad365620e84849af30f7c2064d55810e351e01c803d09d52c3e0b287e780b2146a3efc6870c5a1b7a3ecc15f00451f5e2b58eb48fa3160c6a347cf8b0238ea0e8c5c703a11f262c18e168f8b071c3e247c7838e3652318c5b70c611efe0e38dc68f7717046dd4469838e11a23d8c353161d1ebe1088d548f4f071c6bc42b983820ae215bc1c1056d0aee0e082ba856b070415a43bf87620efa1e0c3b107810f0e1d883c2839f06f40e741d5837a0752271c4cf09c5137e26784de83a706f40e941cd837a073227ec7a709f91cc63d387308e2f1f2438b47978fb21e5a3b9c7d90ee51d063ec87408f5b1f643df477f8f8e1dfa3cdc7d10f9d14f63ef853c8efb1f7c3be475d8fce1d723b1c7630f751de63b187788e331e6c38c47098fae1c222ccc7af0b311e663d885988f2f1eb42cc453d8f3214f227ec79709f907c60df81f09c4714b42bc8e2289d315ec27442d183920b426cbc1c51b2d36f60e38dbc9b1307146c44749838e1d226b0c1c71ac135ce0e48d729af70be46bd4417838a105a6a8c1c71aa134de2c08d369a4b071c69241ed838607b20f5c1c303d50f4e1da83d287b30ed41ec468589aa1a1209ec4d70279079e0e181e683d3070c0f441e583860792100c1c50401080e0e2820284ab071c12a45978afe165a0ffc1c503fd07f60e281fc83f707140fd44f189a213c2275c4d109d513be26884ee884f0ee421343d5876a0f521ebc3b507ad12162c0848487d70edc1f5425d838e097212bc1c704ad096e0e3825a84b3071c12c44878b02121a241c581090512262c084888917160424542d783920b5a16cc1c905b10b560e482d485a707241694d0d839234320d3c583034d06862c181a09a2f160c68b41a38b06068a0d2c583034912ee29784ba9d130e447444dc9838e37226b6c1c71ad934762c18d1c8353160c0d44ee987c2146a773c41d08c93b9672f86c08d3f00dc04044e989a21a7c2744ee38bd21842770c58107be146a76fc2ed05de311a6fec5831bf93b761c88163066d1e3e31684628d2f1a5c3c744bb8afe15d425d85969c3315c470c4ed98d2e3b623f1c16b1c711e3e26785710f1d1e4e3c987e28f1f1b8c0a1878e9db7036c06f80229db315c475a4ed786961b0269cc6c91a71378636385710d1a378276ac5750952117a769c5570c553b3e36385710d1e3b3a768c6c70ae2148c3468ecf8d821f343eec7df0fba1b8a766c5850e0d3b2e6eb839c9d931d941d046d38da61b442da476f895a117a31ac63d0c691cce3b787328c6b18d42da47a582da159436787a50b113b1e1598de59cce1d7e6f2875e9d8b05b4703ce0709ea3482159c6cf05653b0e0b98d449d831b0c70187ca9d7f048422f4e478a4e391a714c58307be12cc7144ebd86961b0a3bdc7810ef53aee05d802289c3133c2704e579cae1f3a75cc2a5116d3a7639687668eb7193c69747398e721f443ad8e9c8e5f15ac3974eb783860c1a75ac1430e5d1c361738182800b00143cd870c9ad7071c6b54eb38b9216d2758c2bd060d3abe267813f09c53ab629385888f271e9c3c947238ede1c8a755c34d11991e063f387809d531b547074ea7806e03023a9c1c70ea53a9629d853303053a8e25e84629d43133c29181430d2a15ac2714e2389a2388a6e8c4d11ba137de7258df71a3513a61e584e89b2313442bd86a31b21349e633822d1a4d3a7e0f782a718c939161a98e988f67166472287b30ec61d5a74ec1ef06313a6e2588d2e9cbb39747254e99854a0e8a3a5c7c70e953a5e1a581ef062d3a56321857d0de50cd619a87dc9d27)) (q (ReplayFast.packedGroup 6 0x15342a5857f0a7e062c4b48387057a0be44af86f302b63d1c4c3418b84f6075c0c54937857a0e1a0c5c5810316259424c893712d6158c363904e926f16044b284990a9614fc37986a312ce149c2af8e3b0a7638120c5c5810a9a152c29f8501070e0af417b82f90de6389449b898312c2261424c815b0a3e062c7d649378d8e39f427a8f0a8f232a3413d81d70a9a152c2bf85830a7e140449f8791126e0e1c17b82f90de6389449e47918b06075c367857f127e160449d84990aca162c3ce828d0f2142ae1458a8c927b24f47bc8940a15317cc32d50a7851e29d2852c1d713ce09d45218a47051a2954523828b0512281c52090a38be63622850c02d0399427e2c08583213b026c84dc05d01e532de65b8aab152a087c52f4d0385d2315a65bccb71542088c52e4cb7843608a45364c99996e340c1468c98a1330c1c2738304a12f018c02e8484a12b1c043264d6f8b8642546b78632a12b00b468550939aee0f5c01e82488ef31de438d4e3b81a2126471d818e8df3195437c50918cfa0b52847c03702224122846c65907ca120a845c579083a12ac31f83cf08bd42260728d3e9e8b15f47a250878816173401e83d88a4b149424a8586a10b04dc04c80228f5716dc3d54f37897219c22c6c52507ba125432a858d1e6e1e72841c90f1c462442840c163071e06ac0d344f38fda1fbc3c18e1b08e213cc2c3507f96d630fc1398cb0a0fb095c12e8095050d41ee01e85cd08160f5a83cc2750082032283bc11d02461182635c1ef18d52c0683b8c49187208545805077a0ee08241108b0aa0ef2c7c1058c6ca0ab15ec2be8d8c9607003400d80c095f32c0c10f821304562be2581d055044a08345815055a0aa2bea6dbcdb7018541d600580c2a0e732446288261195d41c66288b8704da32ba837c30f198304e416c4269a0de33045b3826916bd33061358cc0a0df2e246298267192541b60048019029941ae0038013029941a6832855aa0cf08341098c3ea0cb064c04c80e8a0c7007400780c8989732a4625826f19bd41862ea81e8a0bf1c8c3d4410f8156043a82ec5d903cd33061398c3a988701040f243639bbe0d8a5b8c26104ca098c6218cc11fa62dc282dcd0f1e7941663128256a0af404c0965055843230c229ac5d503cd061e2f98f6682ff05fc29a8186a0a717a435b50518d1e2432827c5271c093e163078f84a09b039c0728022a097010c824c0910185411e04a80c28f2f1e5c3015045838a070c1225043808a13c2820c045009213aa81fc5a3001a16cc0a586a91c4940f61e28feca02b1c1480a835b0a4e1c0473e88eea07714b47c250398fc6229a81bc67d206b174435450338a5615cc816ce1d205a3892818c177036540be7128e1d027240b6023814aa05715142a383849a6b132c69a5029899635da813c6c71cbf1b0472f86f4a04b1b4c7c05023800e030a810cdcf0405407e68e901d03521f442ab83e70909407628b8161090a406e2128022a033122424385170aae06a26e8c52d1ba1405e2968414a02b0d6c4764bf9851e2fe2809c03f008613aa808c65507ba106c7ab4edb9de23b6a807c5c904893b6e76d8d459de2069c0d281611a89403603d807500453f4e0208fd2a01702440764005800a1e62804c07f02553a4630187630e8d377e1ad87011d221c1419f88ed11d623bc7eb868d1bbe1b02803c38d02ee0e0a802c1770349400e1f380e109093fb603f8fec9de305cc0ae81a29d9f05cc7784e91867e1c147488fd70e023b3a748cfd71d214006301806d1fff1c643dc4ffd82e6156a7fdc0951ff300dc0614ff789223fd620d84749d9f3b3c4994ff38a463a427c5c52f1f153bfe0b08efe9fe319545d144fd89fa1b0a264c4c900fe14bc20a4d398d1e34e27f7c62f0dc93fb630784cb08213fae32282869fcb3f947f68feb19013fb6130826d16cd3fae1338b6a9fcb30fc7f28c3a9fd309841378c929fcf09a46584fe584c62d7a7f1c0451fc317640f64fd78a4e3f5a7efc64504fd3f760238d8c9fb71bec72f86c29fb314cc2c44fd78a4624c27eac5eb0bd2146a702ce050b0d3f4e2ea827b03d913861de84e09fa31e4c6ea4ee58d8e3b9437b4fcf870635441bf4fcd8012096221ec3bd08793ef613c87529f6309442da4ef58a463bd2053c6950d1e24ca002c0a700093e6e0b6857103093e161ef84b108293dbe2938f849a7715947258d3b1edd262e4698fbd0e0a262a4c6cfb10819262e7cd898b0e0239f44c64fcb8c8634a27e4c38b057a39ca7dec8d30e0a3ef26a1cd431d41054e2be864308bd053e0a9800b029d3f1e24f80ab1a793f1634686c09f8717b41014fbd91a61c047de4fc18d1a1b8a7dfc4c5024d3ef646d88dd1ef33de468a4fbb808203027dcc09b00451f1e04d87c69f6f0e3c7964fb58cfa1ab27d9c4ab090d3ec601e8d8c9f5f17643534ddf9bbe34527d6c55f0b0d3eae2f385cb0b693ea63148fa7814209626f8c5070a0a0e2c6f84fa582ee3aa27d1c5d51f4301040f64f9f8ba23e7630c85b49f37236428f88da9f33174c1eb4f9782d606327cac4c11ad13c4e1f5851a8eff0344789443d8ace10f43bf84de9f27137c731ce630d793e462ba84c10b2d1e163c2873d031d13f627e87d29f1f033c0c74f8d8b4e1aa27c5c60f098e105239ac16b0e693e266f9872d1d4a1bda7c3c5650a4e) (ReplayFast.packedGroup 6 0x5bc54d818b06aa260c39b43a795ae08a4557418b831606e649d816e8317062c18f8a21149d062e0c585110a260cec19c89fd10f9062e0c5854b0a2215fc289853f05e20bfc19e896b10f9062e54d816f0316283c0dc820713f506e60b78a9b14360e9c1aa8a0f139e15fc2c18a41037204744f643a782de2a6c5078583144a081c1d3839715010e9e54d816f141e289410383a7150128960b78a9b141e062c4fd43a7874e286a507c205144a07f40fd85ed00ae283c5368a2984562732507c205043e08745074a259436081418f8a67043e0874564887913b9288e32a89ba942f17cc0fe49e190f227824c1c3ab1482083c52447378a22144c39b493b953624ec4c18aa6942701740fd49c7840a16042c189c7142603bc02e8d8903f617b41aa8aa1152a08b44e98117148d271e1028a251452288c2f681fd03fe0d5402b8a17044e271a514c205045208ac50b89c706aa2612512c2050b02160c077805d1b1207ec2f68355144a045c5298229149128965148a2513bd29664ee822b159128a611582271555273e4e78207042227324e7c9cf043a2962512c22904562752510c57f0b0606d250fc54d0a96383a50dccb71442287c54a82090442286a510ccb7040a297452f820f044e296443c89cc943f0814103821b043a29e443c89d49437081465b8a7710f2274a508c05703fd0e9e1d38a47147a0814103821f043a2904507c1fd03f617b402b89de930b015c0fd4983841e29f249dc20515362a9c113822913b22aec43cc057086b17b40ff418b886a09fc43f893d031510d62c0865d1abe062e0c5843514b2087c54244358426081c536418b94ba2a841068a7682df062c21a8ab302de24ec43c8983130a0eac05286670251261621a8ab3130626145078a550526291a507c43507562aca4c1c18b014a2acc21a83ab02de24ec43c85810b06291c50780f3130601740968a410cce0a4452a4a0f948e026c1418a430cbe0a3452a48798b02160c0778879110a03644c2493b8b02160c07a893b01de26124fdca59052229ca0b7cab3086a062c05281d7050e0d6c13e89fb141e05bc4c2c3ab140d05be0b782931309283e84f809b1306090249dc5810b06034c067893a941714fc28082f705f23892500c57f0b0603d40d94435886a062c05289ec93fb160c1b8839493f7197449e824293db15fc7f5870693cb03bc503496b84ee177e3798706886b177c2a6854b086a21f41c244358a9614fc4b58277086927160ff80170b6910d6379843492d7177c2a6854b0a22144c2c182ff05f20e1c1c183970672427c49e8ac315360a4c50d49638d8e381a2efc5df156525762b886c91d8924e602b87918be607fa2efc5830729062e49c818b04be0b6c2c08a9b12ba258c01381cd0e8e1d8c4b58791050e280430f865d13fa16f432d86610bbe27a44fd4791953625744b185810b06271407a80fd0f2203bc3338a28938b097c54d895d12c60b6c49c8027039a1d043a6818b12d6019c4e2893d10fe091415783990c4a160432d85df0b5221fc04a8d25127a09e416d825f004e07343a387630e7e3614033854b0a1e15fc29f85010cce105438386f313ca2b2c5648ac70b8627a61fc860293cb02540e385810a9a14442bf85130b060e5c1b8831106720c0477c89e5110e22142c6888293cb15fc2c180b9004606d402681f1148127164ae8ac292d709fc13e85810b0625ac04880f301de01740898a410512290a4b1c95d1536062c2c0858312c609fc13e896b0122256c07989d100ba0a244e7496b8b0225ac6af89c514220a2450749c58516429a4b5ca91051628a24adc5810b06256a4b1c95d153625ac13c8a0112c627124e1c09b01e5258e2c085831abe27b414789e50136258a4b5c95d1536062c143809512d526161d58a54930716042c1896292d716042c18ac313b224f453e828f1436258e02980f292bb2a6c4ae896305220a4c4b5497d81ea0aba4b5ca1b0b02160c0778113213e29023c8c5810b0603d4084879092c72a6c4b1895c92cf16f42f08e91039d25962f0860292c716042c1828d05220a4c53a8a1100ba0244079495d9536062c13e8291052627b484f89e490fb160c43e839692b70444077416f8756291a099c677026605bc6904939831624e44ad8a5b14ba198c1468a7290fb21f41ca495b831627a42bf858312b628f42bf858312ba06cc1ad811d049118ee31d85b492bb29b42c0850f0afe160c2808a3d036602f4090811d14d210544e683f912fa25ec248897881d70244075495b836a28f249cc18b13d2297449c909f141624f41498a72927b160449b49398b02160c49c8a0b01de044c51e493994b20a3c52e49378c4a42a243fc5810c4a179c32d473786aa0cea276c09b1a49062e0c5827513e510d62bf8706885705ac2b28180831727cc54d90a503ae1604855818b085610d439b84ed1a4621f443f8121017a044c4b18a210922259243ec54d0a9624da3c8c0ef14411cde72884358b02160c49d8879024202f40898435127113b62c0887d12ba048405e811312b610d62488a208857062c855827b214a075c0f181e10afe160c29f8501127e221c09080bd0226260451289c3144210c4215843502d6287c6c6879112be344c39b872d0a7a0604363813f09da261a3c8c5830afe24fc2a6854b1a4624dc4b4418ba1561e44691827b03ae))) (q (q (ReplayFast.packedGroup 6 0x1bdc1d182931d8939de2b68e76a1f312cc69740758fb207cc03a80e121ef0f9c03250f58b4616cc35450f380823fd27c6c59b1f1943c61a78916a1df311c65f82e317b943b62d085b10d5135be2d485b10d6e35ba4fac5b10b5a0ee44fa4d978482365c12450eb8b5207fa245c48b0cce1212874c09121c9439e13a8386a1cb014c07442d786760ccc35982d69ec301247b050e3877a2422870c2fd21bf01140f550dd808a418286dc1d7061d41be8378306a1b3024407450d78b3a167c36d50d59e0e01e412450d38d021ada868c1fb03fa01846e750cf8a5636fc77b8736a19b07fc0308336a1971f6428d50c981420972863c3e314e5431630f825aa18701d40f98240a183070c0e3827ca17f072416481f8a17b0dc413f50bb83ae0a1a85cc139070539c62918e70a16f17540f550b58a0a141c19b50b38cf61b6a858c3e300f2104a857c59d0b561aa2856c0530101429636390a4a15716742d586a69ebb1b1c7ae50a984863b5412450a786560ca428d50a594863802850c5010ab5427e33e86dea13717442e984f0a113106c248865509e61bea83cc3e308293e162968f84a0c317540f640c5812a031280dc24f0709402631682829feb17640f54fe78cda04a27f1c4b9090d3ef62e886a69f5b1a1c1588308857704c415d4fa58b020f7c5394f079e0e09227aec42d1e8f1fa47004f1583c20a1a785c9e703ae3c1e7ae80829e0b0d6c1d7442d8fc235042b685230d1a137c21680708b0f126c1de8f050b0d1b7e2ec86a8885b10b436f4ed580ae080a765c24d06d93b1629d818e9cef0e7c6ed87670a761f8473b4e919d963802732c007001203a272dc52f095e37aa6aecdd909ea35726bccd79182538ee6ed8df18a7637b221fc533087d37661d18dd91baf1d9429d8e029b3f3b2c7334d87980216546564d8581e237cc72d818e9af3165466649938d7a0cd619a86de9323264c347868d1321264e4c98695137d35be1db84d30a35340e05980b9004532de2ce85a50c212be63348fd304912b5e0e481c506712b3e6558cb509ba2f5a565c3e300c92b2620a840f0b9a3632039c4c70b2d01c626785670a790006038800100e52b1e37d8ac39caa3fd241dc30f060a19f416c4839907220ec0114abb89663c52559c52f095e165a3c9c79309bd2abe28185969557132c8044aa7896e165c2818507090a2a862ab81a089c3159c27049c5838a27124b3c21f12cd2a7e1398d6e952b15bc732447f8a8611fa4f3c35b13cd2a461768d02951f09847f34a898a3e3c1a542c42521112a0604a907894fb026c12a47bb86aa37c20e8c3911f4906f60de81d0805f00bc3dd47378a561cda53cc3031fc513a629684e894ef092c1414a758912121c1f3901a93cb0af40ef81dd13c929ce2688d9e88e312541ee847094db156c23fc09d08fd29a602c83ff07d5297e52f830e94cf05dc0d04a5599a233ec1758c52948f07fc19c4a438fd21f8436f4a3d876a0ee476a4a298a5615cc70e49f58db6156a4bec68d12f91ebe57c89f50f5e30e410e8b0a86ef0ddc2ad4a07a0fa09fa500c6d50ab5054e25583b50772054a4facaf9163231041058c6693cf075c12449e5866607cc0fa8d991a920e0a4eec1d7060d271e06e8425090925f62b48f5909c51d362588d788e6f15cc27546e7800e052a370c6e10a661b9a29fc6cf0df105be39b8a2102de1d341d7416f8a7e05bc51083ab01ea16042c189e7148e03e44f2474d940214fe0b78a290a7e1d344e382db153e299c4be89f48e9b1d340b78a290a7e271c16d89e7147a291c4becd872141256e0b58e0690fb1cf43f88f168e831e746f98f1682df05bc29f8a29116e1cdc2c085830e82256c048909b04811d063a0816f10fa1d245238a070526295243eca430e831d043a6c3ab14411d0629f8a290e6e28841d7887d138e0b6c2bf8583153e27745338027039a1d043a6897d0365298e18785d114bf0c1433e86a6945321fc4e880951f7a283a43fca9b14522a3239bca21075a293229fc737144214fc1d68a3d10fe291a39bca2114360d541d687368a23276428843db8086174c1ed4a5d8b5a096252dc44f1aed28865108a4c92e725cc346897694b3001c00480f292af033c069895694a707240e38386949f02547de4a498c5616d2521ca47140e0a2c52149cb80ae020243fc21d13951cde39b8a468a2321fc2884a418746375c37d4a2984c2298a512c00d0191283e55f8a9b04de298a4fec04120c127ee04a825493db173c4f0c04103d1277e18f839693b317b40fe49d58cea0aea4e9c397070527464f98a6304da2a6a4e7c5ed063e07f24e6c5cb0c21260e2e78982938f29341cc8a20930708fc11cc03b03d106e611c81b892d7198c121494b857a0e5a49ec06d0e321d1249dc9d9043a298a43fc87f13be0874536487f843e28a243ec57f0b0604740d94737840a28f4103821f148206e4529453f8a7e1cdc52e822113a51cde113821b139914fe54a8a5f043a2752288ca5d13a6089455043a792a20ef44a541b98bda062e02b820082df05bc10285831536062c0dc851103fa07ec2f68057074e2962288c1b903162a6c0b78583074e2a04109829105122b24567887f151d0e9e1d4839683172a6c0b7818b06aa14444e3820505260a2c1d3893d0be62a240ff822700ae27421d3c205155e0e9c11389e08a23) (ReplayFast.packedGroup 6 0x2aac3078671049209141ab8186896701fc71080cd01b224b4259812a8d2b1a1c34a8e231261231629387650ed60ade6f98e1b056d1d6e293885b1c961e743d087a91be61e6c3b68d85123a0d4c06684cb155623143ad86fa923b033437084cb15560e8c48e8645123f1bec361864f1e5124768878eb8918b0364462491b8392071c1bf48d58d463a0a42dc85b123e3454460c7a90eda1e746f98d850df60a4c1d0485b90b6247c6fb88e490b7247c42d891c90bf15ec351866d1a55216e370857b0d46217c42d8e4b0f3a1e7c078872d1a3237e419f88f51182246c3218d2b0fca240a460c16b0fca240c15e89dd0e3a235242fc527123d216e42d8df9123d216e1a988c08dc31b8403989188fbb1b242b487dc8dc33ce442d8073098a05ac37085750d8e3d1c291868d0ad2133c3968d410a7a137c20c83bb1c3e1182370c16b098a148c3468569122e217c544879f07761b827aec647050d3ce642d8073122a447c383485b80e6216c48843fb87ba123c1fd485b90b601cc48a8e7b82d63d72734c5d30ba23872689ce4f11e51ce60ad87391a25390e01f814c93271b1c4c94e178ae218bc38e8e7b0dc936562568d949bb337643e94ddd9eca1faa69dce010f1a34ea6ecce1b1b85367e1e884609ab71a7479c4d3188321192608c0530045268e2918fc49343093c13e4961898a04b2397c3a102b33a740c2407380e6056415ad12d056a38ea345c56f1cd10ad60ad88fe80e7056403982b510ee033c6c28ec8856b056403991311c8624cc2b5816b074238843b380cd0e5a133470b818482e339b47334073a2620ad4039835702b205c448682bd05520a8443b88dd1c86075c4ee8933060a1a1c291813f02d61cba0b8c1711a461b3c73387e91cc21a2a3bfc68713b90ad60ac82b5226a0ad40ac877f1bba25823bfd131056a056415283a31bb235743b2815b0c0237cc4d086fb0efe19544d142b79fb21bda15ac15922760adc0ac80730746367c6ec8d5b1aba1d943b584f502ae16e46f98d851c361bdc37d85330d9a1b2c2c485e10c9e033418882db126a232c486882d1062180415e859912421c2c2638d31056a3044237892ea2770d4c46551399be63614895c2930df50ade0ac912a82670ad409982b6a26b0d4c1a489609ed33da4230512b854a232a88fc4c31ad11c762b780af030905160a2871d01613e562628462831b04c40c64e6b8b42008a446c3cf09e1207634e86848f1f1314094415982b244c2387c5bd03a90ece1278386831b1c3c3aa41599c021fc43b687ef0e761fa43968de102b23e54260818d076621ca392c2ad07410ece0b585711cd506360b58571030a063c05280cd025105660398de11c021fbc39d87e90d8e0b6c3f0872d02d615c40c2888d031a063c372808d005613e40ab81590a7a05141d9842f0e4a207438446e18e5a1f840c286e1014a1e3a882c0a90309440e19e83571b113dee03f812c9d2701740744e7786ae07fa738d0130185012e1e68d47202641040254e17814a04a244fc48f1c2d01ce44f88ef073201cc3834dc38a4e217a446c16b111934ee2b48e7080e7227c03988e71f2a3784475489f87321c1c44f8f951a75227e8998dc3069e01cc88d889e9b87390c69dd1330fae24ca557c5090ab5267609f8d3a933715d42548aaf0d61265e1e78a2892c70244096488f8d5615542a28f81079e174422f488d8ae2060a42fc5630b1110ee27a86c081a313ac6e18e2480e70344039885f087615b40b589631d26223221dc073226a35a4246856d02d61b1c7008d210fd213e4396843b0a7a10bc0c2485f873244d442dce430e0d21661548c0088771df43f0843b22061b8221dc56d0dca14dc21d40d180e61a3c1a78f7b1ced01ce895913510b226746b4852b0ae605ac7218073096a223c4cb80d11335216689a885f0ade15cc295807310b214a40b5852b069e346c3b387690e5a1e6c3609105030521661a7885b10b2447a430c16b1d25217e1a7885f10c2447e00284f51c751a4e1d0868b85160db20a0c663090d00162b7816b069e447c71d8d1b1bda1a2c349815702b21d943b387690d9a37cc396879b0df6060c0c286c30bc205040025137854a357289ad13511d644d48998932a26b378447787d78a461a543eb5133869e1a3c88f513187321c1a3ebc16b0fad44be1a4834f11bd44b61a488fea2570e647665129877a148c2b384de95531f543b6839e95272aa454981011429356e6ec84f51ab5449e35a8ee8a24b09d40625123819e3612890c5d307a5447e71d8f7b873e13d47bd4fef8ada3fba88ec6011f251a6e350869b0b693dee7bd87689f27148c7c94f71869e38ba3c2c5fb1ee11dfe6f98d8522121bea068c0d10f0a1dfa886cd77221a0f5a88dc2a9019e0e8c6c28764a233445446c4d5b9ab61b02213c629084d235e46281d711ad445e6a4855aa22b0af44ee4e9185523a423c9c7930dc1444e34690a48eff127420d877e9b7f14ac6df44af8a5e0f7c257840ea223075c1b24da7876e369a887c2a1074544362e9827ea21714ac80990ce931b12bc1ef852f131a396a884c0cd0c9e34c2883c4b72005441609f86871b7d440e1dd91018d0e28a287fc60f0ce143f6343833f061143ee1a486c0a1870d5c0eb90c280e3106c038407580ea008a4a5c38712960e12762c7cb0faa03c46f9876d0df6)) (q (ReplayFast.packedGroup 6 0x4342781c5271e0535660d68d58a0bf44ec086d05f02191de62dd83f700021de41df4e6b838639ac0f551518076453e2e781eaa1bf0c0c86f49e98b6e178c4f4514d813609728a5ce8b1b7d2d7e00480ec84e709cc5af404b8a5a012a129c38b22920af41bf8333060a0c1c0fa81f31d161a9434e82530b6945261c589e4a28f189c12d5145998e315c16e8cd2a28733441898cc4a2831b1c70183a088eb1e046f98474896715c439687e11c3212cc708513f8e561f6c70c8eed096704fc259507f8c3e186c1c24c498906121c1f380e8987b0bfc7fa4bf180ae08c40434bed987a31241098c3284e709cc83f826d171109ce139826f16d52d7e6298b5f20fd2f065f88bc109ba2fb2789cdcf1e2544f63138256a277158424f858aa26f04dc0a550cd87320012780c4bd0792117c2308669006e104223acf3508e92a9e0718aa7035a150c2a384851483145c0d045398caa0aa452044fb8322063c27d85390a763c0423c50c986e234927afc27720c1383630f8dbc9b873d7c7068dc29d433a84184503f8666169c35990cc86c70d8c1b04aa7835a2a9a23fc55708fd157e28f855e9ec71acc7b14da38c5243226d0c32706e236846d1825c93cb070c4f2401f803e40fa808c48f202140760ae901c8d5f0be433e86aea26b448c3ce4fc5883a1b54529864309563f1463f86f30bae3032896c09b1d254496337866908c5445e323910f897a119287ec3e10819380e7018764a1e317643574b5f84e22d7a871c79d0b1542fe02281ec911b3f8444681eca1130ee41da84669fb30b2c85f4baf8d8e1b925a1cb4302062eba7e2c6d90cae2abe2c0841d09562abc3584fb391c60d144794faf869e239a7c4c5ef0d6d3b163058ec49f0701048924f6583ae0c1279cc35704913b1630285b49d73191c232841f21920a0a752c2a107413a8e32384649d433ebc1824e8399f6325c1328cb48ac7158c6ea4e818c863a8a731c643097a117a72bc4ad1ca710742434e3d819a049a70fc64b0de5157e2af84de9c0f135c26a82d89bf312f43384ddb89562cdc1db86b09a87183c2064d23883a3eca59bc4d10b021074255908d166d34662c08e809a270f442754c7f8b021074255908d1a5218fc31b899c9857394443647b58c060efc3b987b4981f107c12c44a7883a129c7b94c0d8b0242344ce4b37a116445a555c4ab083a42342c083df1e62267431f83c71a5126762da8d491c79247e1f287ce9183181420848298afa394a413cb3718ba082c63f477f8efe1fa2370ce6309c517f629385fc8d430f9428d45879a863452215c5612111001637086ff000a161c47189170a4e15942c4879f0f421e6c396879d1be61b84215816b098a190c35085fb0ce21f4e32786fa8d431b0c35e82ed0305161e37086ff000a161c48a856b0a461b842158189122e162468987e50f3e1e844808d410f360af4350890f057a1b54291857d098a190c695868709c6137c36086bd027e0eec19f8601060a117c45f81d70aae108420f825912951a86291856b122e16243d0879b0f3e350425f85230afa190c69586870d42138c26f86c1027e0eec19f83051fda118c02080bd03d1161e21580050dc2447c48b85870b1b1f9448045878d461f4a270c00d003e052a215c6e10dfe001448889170ade149c2c4879d085636140668aab121e126c00285270ade16243ce8df30b1a244c6c286fb09720a4c602442b800a245c3f289010a4e344c2b785890f421e6c3cf8d410dc222fc21589151d42238c15e8827121e13843008587027e43f43614827800a149c2b785890f3a37cc2658d850df6033406c864f1a5e244a215c8bf122e1f9448085270ade16243d0879b0af610ac487849b0c021b0c35e83510d0e217c6958669185510ae2bd89170fca2404293856f0b121e843cd879f0e5a05ac296842b06ce0d4447186c10d0e1c348178c0c885715ec3518d911a5604fc322842b015e234a401cd0f01911f5e71284f10a5a35da3bfce6106d91d6e2e98d8c86a322fc1a888e28d17009c2e181d28b3337b4345839e887704e4099c04502a1001637086ff03121f5c2cc86e1062200141a7843b11da1a4c48582bd11da08146078c0102660a843a888db0e7e19140eb8c1d039e2faa349c16b1cce1b3c69187e90fe239843b686928877230472541cf8b86073a002c599087614a4370875b104e20a4717890b0efe23b468d80050eca1da44938df30f361314321891e8eff0d5c15e8bff1d8a0a84360877f11b520061a488fc8fa715f468c42b78d821f2c15b87d28e1713ac77b8e248d2b3e0c3b545fd9d821b0c2998e568b331b8437f816b0876376c46488031002159472587e51ca2381c3ce8df7117a22ec36686cb1be6361445c86fb057a1a544ce85ff0bfa16643858133181d267619f8e4b0f421e6c21d85290d7a1a1c4ce83089bb710ec3008353226d34663218d2a9513438c482491d869e0d4c45c485b8eca3e243b347d7872e30523adce4b0f3a36146f986fb0d2b0a4c72e468b8ece1cb4752443b8dc21bfc21d44b38d0e36fa21dc6e110b61d6c0b584b311da43c468d87d70ece1da44988ddb0e5a1e6c2bd852d08761a1c34a8e250d16249a259c6e102d62a241a988c9123a12ca544c6e1099624741d187651be6361437d80cd01b2193c697892c923b132c15082a511b6232432281d700fe) (ReplayFast.packedGroup 6 0x54e0a98fc496cb15e46ed46e18a461b825adc00721a927961ab89e4911b15e444649f589a627d25a6c0bd1eb92d262be8e62923b01fc69a4351923a0d425a3c57322150f0e01a83c288ef1bd472a8476968b127c82f4b1f806e3dfa585c6d71ec52c1602183db08b6405c7cc42238af2344a10bc2170446349c11482271615088e10b8b0518c208ac6364217842e088c1088213163d088e10b8b110432329210bc20f042e085458c4209844608245f6820f042e3102111cb452356086c1118c66968b30cc618822918710826103820d0411068e2c1855b0a1a068a59dc1c70012007404d8d44940329f45004af596922d341708b46940306940ba825490fb21f4148828f168921f65b28293167520964aa868d12a1208e1c680e32009204e05e8647098a30243389087024d1a5e28f869690231cf43f88e008fff1b1c70b45a98b5205ac41187410b511f760b5874190fa473a2d4c5a92202204a2d4c7410b5220aa3c0c13f0b3116a63ff801d002e16a46f791d91d1116a63ff87810a0e20440bb8a0110460ed400785ad0b6200842d485a10cb61f742668d690d4e053432a8c29185e2f1426e88248fbb16a42d6865b1f22208c007801d002e1f7406180ed001e005c041865516b62e8c57a80f70fe935be39b8301145120460bb8a011ade20cc40891db869238c28ecc1ad01d91e063ff87811ade38dc40d4d6f835e206a3c0c7ff0b0635bc295851d02ee2804419881106921e0441251d79c3a0c0c27551d585ee0be427850ed876a003c010814b21da13ba3a0c8230e82392a279c49109e5474e32a8f26a3a30af41aa8ea0940315fc1dc84d30aee2802871c16b031d11d623a90e295f708a41118afa89e719542b0841b09e61bd28e7c0d9031d472e26e8be2a2031f9488047dd876a003c1db80170a5e1f7426391caa20320ac37f9100a39b075c1225101906615c41da88331e5e378c8808824975f379c5d74c09898a02f46044bfb85320a4c5fd51cb8102103a8e4c4bd0c8e45e2827c6cf209d471e0d6911ea28b13340d68d689a871cdc53c8a288fbb0ed41db852f098e350a172c2e522891f364d1868d0fba1f328e2c68f1ba9454611f91509db3148476c454b8aa2152c28d51c38176470603e812c9b3b19046ce50238ba216d2019c5b907ee00ca357c5d90d5d2d7e0cd90e48ef70244811900a88e7001c5af43fb87ba0ef420d83fb0ef611ca797ce010d1a3cba8dfcafd042230d28dec03b010d46ee730836a9f8709047e18248a3731c0446951b78fda1e0c44f4e538c9e033472951b5882a10441e48da68413082465251b3869e16628d8c2a902e146be37f88dca2d3155c22f4ffd8a4e44d472447978e0a234a348c2931e111a2634886890f2d3f868208fe09e2707140e182429b17362c789478789ae3ff23afc0bb22d10ace36782b30ebe1bf21c4c78707113f2e2be8fca9f4f160c1c681770ab63e9c1c24bf595da26145fa4f4980723d228d6c0911a1146ae636821f18c146a66318bad052a32028d3c31f142d469602383d4966f15e459b51a389623dca82ec5a70c213b9682e8ee503c9468662480eea33f121432d4db9808636e28cec5cd1eb5466e5fe82651801369635c8c12806700cc6d241f180a2178c10c81f0a33315e477251978106275600880c08f7304c44ea406f8f721c64037519586220d928c9c03d1f312f9e8c78b51a32630025a7cbe716a209845a74be784da098c5f3519396ae098c5fe51918b5619328c7c25f018d410e0b58f8e9e6b06b46f747d38fa6394a772c0492085125e77f851a88ef0f7424b84768f031a3477244718a4a19543ce87811be63cd4238518d86920aa472e518b836a00128c4c1ab075d461e29d8184809705240255185806e020c8c1c011018546062bd855a8e5705ac0c28f770e5510f6294868d087945fe3678e670fd23984765410d821a162a8bec3bb0abf1a1c2af50df8bb2437a61bc1c9038a0cca413d17d186e0864413517d839608944134fdb8caa3f6a8bdc02916c145e62bc83c508bd3fa61c583ae9adb35b430f80cb04b530ee1a48dec96a70274076426797d22fec1338b52918b23141d04a8f98763fa45478c80987730fc6298265187545de07190809dbf05d40d04cd3871a0e3c16c4cbf97ba3b7c66942e585ca0b841758c4485cb311c1728cbea037008c6cc901aa2eb195c7b9473986961ce26f2cde522e93b2e0b68ecaa2eb1b24765436b8d920daa34ac695074145ce29e878309ee11e2787cf0f0b69394e2548e52a2e3018c0ff428184960a02808c6cf20213b267848ec88c7f18fc2da516f8ae6351c867516d816e02fc011509ba13613c4712845b0a5a3d6a8b5c5ed1b11292626984d50a9e154452451698b9a0f628b3c43107e60efa77ec46f09452fe6283832317f13026323846297f3366c10080610a352fce77e839697332e646048bf917452e665cc829305362fca5cccb9b05222e628b2c011001202128b1c277130545865f58c01040e2fda663ccc7178e315c1738c44998f331c5ed82e517c9331e17782e3198d457e07d8b52857319d415c515da096423c207419181b2056c0c8515b8b9a18428acc0532015455e0b981a0954f0d5415e8dc7066e17d46c444b7896e2a9a8aac5d71eb5454e009801901d904de09b817ca27705ac39c49c18ade15c44e045118a22)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc3908a87051e289a390c2910526283238fc5c50e32075c26881cb13151c661388abc8e1f2ab41498a148b8b077c0588033011e2a2c26a84d10a12142c23485f9045e17142f2c6ed0d4d171605885c195722a9435c8ac4877f175423481e90f4e17e20e5c349119d02c605285410396153c2e28467037e00cc26880b1047e260c12f8abd14662b0455a85c10e1200ac21c87c112fe1dd426e83bf158a0fb44e685ed052229ea058c0a5039617140df8033000501ae3378ad080072af44eb8ac1156a09c408180250b8210e438487c10f861c5c38f80b1000601aa0e5c1bf011e2a2c0e380a50a9e135426985410c3e11a413b91630c0e3b143358d7108c2275c55a8ab707e610cc4bc41bf8066023c54585090a16072c0df8721037e1c3c3348718837f1c3c1038a610e1e084c10781bf006602945198aa5157a2b0455c82f105fe18542f285c515462b1455a86750b7e13741d887990eee00ba390c4690cd217e2387c1cb14f51c2630a84390c650c2e1498a088397072c18585ed14c2087c55c430b839608140478a8b142207f4185831f1b420c12185ca65043a276a0e5c30b202e275c387808f15160c2c23481cb040a089c115802b014a2af45628aa515720bc48b585c51546286455a81c10262023402783b109ba1c243b8802e8e1f0bfc4eb8227154917162a784d10a823d84394840308c911a60e384d509a6187c2ea85b4861717b4185822b15710c2e4eb808f151600ec26984d7038e015c011809b143200cc0eac2931581072e019808f1516071c16d84d309ae28ec0e5830b0bda28dc11589c90076015c011809b03a90c2e16d808f1516072c0198a3b040a405c4e4822b146e45ac0eac2931405072e10281c709aa134c268802d145a09b410f821d146e27248b585ed210e280c51a808d01f2171c0ea87450e3e02c4390861f1d6500ce0478a8b061600cc0e58a310e1e280c0e380a509aa134c1478a2f0be611a46ce82868067023c545830b0b8a00ca38cc20714d51c3e185808f1516171678d80a50cbe0a1a019cfab0e1e0c2c01681cb011e2a2c052825f0c4a071c16d84d509a62a945308a7b050e17cc69a85b51f3e2ae42e285d3061a2b143a28ab5063a1ddc01981fd046a275a387c1cb011e2a2c7d58aa514f611a62f98d6b08d2004473b430b811e2a2c31281c71c7e0c2c17882ff0e1e1de45518ac514662ae453d82131f5600ac0e386251c7e2ae426984d109ae026c78d84ed03c20da401187b9009a014c3aa89d70eee1c64081803300da351455a4779845e469a387c30b05e2023c54585530aa20e0c2768ad90c4a071c26a84d30be616d40f1905886172a940e5c08f1516189419f870f03961de412f82711e36287482c825906e2004455e8a19061628e250ec08f15161c3c3bc825f0aa6154450e82f90706416250ec08f15161de412f8f1b143a2a0a71fc4d509a6179c2e785b495070cfc1848a7b20b20af423447798e1e0cfc0478a8b0c4a071c26a84d30ef217cc2da81df03c6176450b8e3f20b11de6387808f151618940e384d509a61de42da81df03c6173c54188b68ef329ec7b185e70e1e023c54587791e363eaa3bcca83011e2a2c0e384d309ae09dc0eb81e1049e008c7d58053014a153c268854115722af44eb8a4b02061de44338ab5023611947b04f63811e3d8c5454fab851e286250ec28f14392a0e107822915051c3e387833f060a023c545837115611c3e19f808f1516071c187870f014a0a1c7cf85f31ec713b456cca1914730a3c53d4721947210e451a470f867e023c5458625038e0c141879059057a11a4390870f04da2982390c4d509a63eaa047cf630cce023a387c243041222da2e2c70f03aa171456c402d805a00ac516408f94663d8c131808f0056417c55b8abd020e185c21b80b10e42198c3888ab90b6e18ca569c43315a5417e32f8f629f3f13542698f9e861718b430c830aa02f08c45084fc5833606d2535c21314d529be0cd83968617135426981c50be607fc2da81df061617445374f9d851229ea7b1c28d15813d7601d823b01011de621c87789dfb3d8488787289cc712f420a4e558cc617b45244e17822e42b26edc23d229d36a6268850909fe104c20a84511ec104ce26884d7026535161f687288eb700f43ad46038b7a08343014d358bce34d2301c5e30c0534d626a84d30b923e72693c04f01fa01b2689c039169d32fe26884d700720532652c6ed1f79304601b84d309ae02446084c6d89a2135c7214c6789fe4282251c3bf0702128a3c4c0ff08621e22135ccb116d609ac6404c6184da09c45374c419aee437c70e4c2f88722b42569c43715a52f962c0850908fa156a5bec09b01d12de624e8b3295232dec5bc8b7c86bf0b6c66382eb06360d7a175ccbf15222f1c1758be4937f26cc1de89be96f310c45bc437980260064074437786f20dda3c4cc2f07e61dd43c48efc98731acc6d44b4f82720532133cb4f04cd30ce34691288f5b16dc2f086310f5a180a5fcc51917f11de6014877882a715f40a94b5f81362d7a25fc4bf238530c6295916e985f17048b343c38b8e0f0a3dcc2e70f7130a6033917a97e304448744bed884645d25e2c03b17e1273e11b89ce938315944e040738dba01ca23fc54f08fd27f613d89fc884f02842134a3d947a16a25d1c2a90546234a0fccc3703f1) (ReplayFast.packedGroup 6 0x2e48798d03132a407c80e814b20060f9c3bc8d370a86153c19883270fae146c28e834714fe28c40a185c105162e5a0a1c34d02862f721a6c34d117a1e94464434791c623843d288ec868703440d28f370cae069c6c18c09038606ac0718bd309723a2469b8995023a282401d8283203e39ac7fa90c92006150c3eb834711c60d7453f85c10c2a0d0c1a0461597920a3c5ca434786ba18541a38341117118566508c69051e2eca0d3c0e317a612e4143827f140e04740e38e891a6e26520d2c1ab0972069408e89c90ce209cc32c88b714220d9c10441a58972069464486710cb21d240ff8c430f5e2a3c45b41a581c612e409341439c5e050a068c0e3097226640718bd3097212dc55080d10a2e058c51c85430aaa155c0d28a5307261c040a585a30b661aa40e181c90c2a331c4248e7d1095034625c80e317a62a8452084b70342155c0a58e291472140c0d08547034e16cc0e181c51a8a36045f9870101a2377c4b54d81838e070c84087070cbe3f7c54788069a8b0054043812a933304ac01b812891772f4c806812a868322fc1a088ba868f0d1c1a688de932b038c09380b91a06407487b476b873e1dac70d85651bf6162c4ca849b13310d0e471834311e534de50b8d9b0f9d342e25b8706994b10dc5484c89a00610746174a4181c612e424387cf0aae2902550c0e3004640745509002990b315c65a826d1719200e268901310052f465e88c4e8d6f19e435b4c838b3e4172630c9fd06b63f4a617c007002203222f1c0510bc640025eccc9505262ea2543c3870aae2a1c6cc4bd58daa0e1a5e9c3b9150d2f46647826119592f365f58bcb97fa09846004af1876e0ee424185a895c708f44f64ad999422ddc1388cd095ab0b141b14ad38586364a568c3b7077216a425c8ab0959b189432d4ac18daa44f2535c09514d5096e04a825a9563120c556cf1b1f521212551cfcd03d12a265448902953f311c643826119412a3662f826118c52a1e1db8a390b51289600d8a24950732d45c68263192d29fe6508bd705be32724f9ca9b151a098c4f9426b84d629fc541826317112a0e6498a7f84e209945b34a718032002c0644a6b806e0322532c28f18bd28ee2689180859b16cc3598023059a1a1251cc4b90909050e0a18908946f038c7f1477f8d9e09343bf8e66946b098c5e98bd905c22f52518ca31179a32241738c82946328c45e882df190928c617682e1179528be7f08e1c941b15945064a2d8f3e3ab2513c00b027636ca50ecfd50c21285600c800b018128367b78184941300e40a54a038bb23e824edc50d0a160cda4e4c03b03c9262e80a82489303042407e8b4292ff166c78e4979827e3eb24b3c01920e925760728d3692b315f470f48458af634aa420c2db202a0222092c1251145138e0a184e2824b04947478968824b23246e1895f12ba256205dc5570a8e02ec25680e308c200f409247c38a5a01f426590568f83038c094476f883a1dba1cdc2a9228105660ac839a8f73053c5a783068f5b09647d4825702f6156a3d3cd0f1b991e667458dd08eef15c477d4775945236ec6df477185f23fd23abc09b01d91d563a28b25174203f460247458e8a04040848ae28e8b2bac07f8b9a8e433014578810316b11c7e58a88be8e1f066c07947098b7a089468546bb8afa119233bc2c70d0919d62bc8d188c631a9471246158a3a03447eb45e58a5640b22e6cf7f000e402a140c0a50501022e003808a8b8b191c05e8464867707d419d45c1828624522dfc0091e41136e6c5833c89a7373c19e44678a4e1a3c6ec8f7c857317342e58e1c831b002c0424131826200ac0c682b887a714ac06843bf80ba40821d8c27d1fca2372185c5d5201d075613f8a8f11b9023e2ea85d105d501ae1b08c12806712a420e8f3f1dcd00be5698c2f15a900b60cd811b036d000e0018033011e2a2c0e384d509a61424285802d0c3e00bc55881d51b4201ac2fc9023061d075626a84d1194a0c320e6c4d509a217920e0c30f0dda298a0dfc1071de502c6566829114fd01ae26a84d706e20c6c16c402f8cd200b60df8003005e02c401980a5050e00b455e81cd038210dc21c806a839b22dc26885cd038210a430783d283832a7c30a8ac0805b2af40df802f0006029414382db005a02c40e687470e2200cc0478a8b03aa0b6c2e184d115822ae450c86150e12259c54f8ab507da10a41e9859d1b7902c60018a60805f09b4001808f1516318412f803314e238341854003816200cc0478a8b0a12142c001802f04be0efc38c402f800606fc0478a8b116e09dc55e808f151606fc00188b704ee1504058803305b6154401782f105fe1bcc5198ac515822a8c55c86750262070430a85bf09a217841d8868d108236043ab8a4b05720eb48ca43b1908a1eaa017c1bf000622dc0f180b1005e134426a85c0805f2a942a08551011e2a2c0df8003116e09dc37982f90dba00cc05880a50a9e13445608a3315722a8c3d686310d7607041f687c10e521dd42338ab5005e0ec421c84db07e21eac33b86ff1c0a2602001c70f06ae171438c81d7037e00cc2a8850b0a1a150438f88dd0de60be419c823100051c7e387835703be02c426a84d10dba170635385c08e1f17140ee81bf0066023c54581c709a6135c387809b0046014c001c0a50a9e13442a08efd00051c3e019871f0e1e)) (q (ReplayFast.packedGroup 6 0x23ac88c88c691b32e545a98aa11fae24c415b8e4b0f421e6c3cf872d0f3a37cc21586fb0dee3a3c6fb892b0c9e14ec49988eb0e3a074446c88fb0c8a0d248c686c310e62f262fd8f3695432f248ed8aa111f52f9603f8f8b082e09125eec4c11d452e565a989090fca24c45ca8bc98dfe24ca5cac9090d9e399c3f48e610fc21cb461d813096a7128448a4b45896a0af420e86b1211a14548818e8495f319542498ac28b2b16543384ac395863c9a56bcec91ca63882550cf35073621ca53fc62d1c6518ae211862a94a708ac75e43378d660cda523c1d7217628e6823827e92c7258c0954a09a3761fa2056c0ad1ddd128638284a0939b0f8432d49c9800e460a4cac41b0caa1be43f491730fd9128638084a0931302ac5a244a1894224c24bcc5550aae0e0a4b5c1ab1171247e0b6871c918b05ac408c8111f1d22e61c78e7486df399c1b787e8916f0eac65442818c5a0a02423cf470e5a39843f08130908702a4156872e8ed715142aa846086df39841b746e382062ffa1b7c7e10e5a1b2470c86e312f205b43b5836e907f05b488242b78fca0ada414c3ad18291dae125876a8c7f18dc31f4823817e3c52403c2a111891d7e321857d098a20a43af845e8fef18942f8865a8faf30246c18b4c8f4b3ff4439476b8e5a1f840c286e5014a4022368c4bd21fd1aa63948b4c856f0adc48486a90942245436881d11bee23aa368c585036a22c40b585851fae3924002879d10e603c47c746a98e02128215bc2b709411a1605a8eba8c2b12fc76d44a1894224ca2d7c1ab1e09168e0d58822894316147eb8e7c88ef0eb460042b7924a1c0447d8909122a15f42c286431a563f5c3438349056d0dae054817e826305b41b585711dda38647cd870d02610d7e32a8476834f0c7c0d3435d884e0dda1a3c9fb04e50d0e1c78eda86830cbc1988d8a863f35dc8eb430ba0823d520d3d04118823fd43eb41438f561b0a068c5751a31023e02f85090ab62f945a940758386071482284110f5e1fdc41f84a11085005625c80e317a603440d5801500ea0d0c0d381430682403432f808e85ab2e941778b96811f038c25c812717a6348c80c848714ea108c05c808f0c9a1bb41758d65198d023e2cf830b011e174418f82d5198d0d062d181c70b5e0d341a0811d04fa197c3768d230c990d0600684b9208a049c32e8d2321ea191406441438972038c5e9801500ea069c06884b702860cfc1a08849068e047482285fb0bf90d1e0e38fe504fa211a1a0c4b901c62f4c00a8075034e050c06881ab06c201d407184b917a6403400a81a702860d0418f865f20310d063348244834f070c7e9900d024d050e03a801501c62f4c0a18163034e090c120865d201a1f3c28a8ad6834f038c03a801517a612e40e2900d15f2049a0a1c07501c60c7400a8bd30286071480682490cba1f3c1f3820282870904405900c80eb038c00a80d103562f4c25c814306ba0d0c1a3865d142e01d40d38340868f12e4071834303560d745e987cf1b36069c3348075068322e41ae82eb0682424487743438296282401f81268287034400a81ab0285069e0e181a7216d0c7632c891e834f14d401d89948287038c0b184b9096e19a432f9019090e1f3c2a185030a2a0f9c1f281ff06ce050c03a902d1172053c383835f0c8a14d20a1ce891ae6291a03ac209042e00ec85b401581a201d40a180150356038c5e984b9024e069c33184871d361f3c2a1850307ce0f944e68367205a053c175831d038e340c7d4431d951e09fc46641a78082453a00ac1ab023a28248a88273050e198c0718015116e234c755915117a612e425b8d23090e3a6c3e78a750a86140c1f289cd1a8e0d9c175876b1311005600a800d010e198c87c414380ea03440718bd302860474806915104e60a1c4034143828606960e181c7151e09fc403414381c612e409380750c1a2f4c0a18233132a3e820a1c0e30972049c0a1825f151e3ea43a48486828701d40718bd30972049c2fd80d1035612dc0a180b90cc629d20a1c8d3119a236c1a785fc80eb03440d580e317a612e40a186710cb2195c0d281a70d520d0c8228127049201d405c8259151e23320d3c1a50972050c06881ab01c62f4c0d3831d068704748068273050e211a18ec4b901c62f4c06881ab028619c40d386570cb212dc82281270492091403a80070086080c2ee831d064a16d438386d10d0901d606881ab01c62f4c03a8360834f038c25b81c3201a049c1a38706834b12e40a186710cae196406881ab01c62f4c0d3896b0c2a070c0d2900d02ee049c59b80410296008c1a187d68c2b12e40718bd301a2050c33886590cae069c4b581ab0f4a04746d5861492d706ac07184b70d521e9408e90451cfe1c1a3d2c12704e60a1c403900c834f050c0718bd3034e1e9480685a30b661ab23d2c4b901c62f4c06881ab028619c432c81a70d52092412283611d120c7c6928ca90ef3322c1458bb68d53038c0e181a50bb2403474481771a92049c84890e71405069e25c80e317a603440d58143029e0d3480681270c2a0d1c0d34615998e0bac122831d06c10d360e481c3198d0d1e0d280411a56008c1a1c5432005069e06881ab1a15069607181c3201a049c020901f00ea0e4a0a1c0d10356038c5e984b9096e160c0d28f370cae069c0e18d8318120d0c6928283023a) (ReplayFast.packedGroup 6 0x36fc1dd868708821eac35f40d181a20d046b28dbb11550d0606881ad0d8e1bdc3f487f109661db470a886e867b0aa443640d181a2022a0ccc1770ae614ac2bf84d1057a058c1c8891b09a605fe36b8d5a82b3430c0eb8305028e3a2c68189a081a303442b886c71aca30ec45482bd1c620cfc1a988a31bc6450434382a113ba2292068c5730afe13440d681770d8e30ec718833f06a60e6c3fa87f310da219c15e83911dba1ad4359838922821a9415089dd10d1022e04580d103aa38bc48640d18ae23d1c6f184b30d1e2382045c08b01a223bc6eb88b4811706b4068808b03aa24a443b856f01560aa46f8815881a3034404581ad033204fc718834f1f5e05fc43541998ae636fc1e9867d0cf238c419f8edd225d022e04581d50f02022c0ea8dbf1ba21a1c0cc41d5869e23ba0ccc1990ed21e6c1e1408b81160346718834f1aca229a045c08b027e034442d81999a3623ba068c1ad01a1061628a86b31e650346718834f073621aa045c08b098215cc295801f21da15fc26887371b7e0f4c1118dd1111e19f433c8ecf030a058c6ab8199032a03442ad8d8f1b46112475c91af111a09a20ccc163067a018c6c5802301ca1f42068c1631ba214ac2bf84d1032a03446c58339067e38c20c2cdbf0ae60f4c33c84c1111e3e343438dd10a56088c39b81ad0732022c1b0912f1af2061443b83c30faa1db41d2810102122ecc7a58b1a830b44bc1cc8361199235e40d684d10332066c0ca839f1aae2ecc068876714d212cc58d80ff10dd022e26084290b0a13641cc84db036203d404583ed1ba20f14711903d06a20d9c86f8ccd19960e04623408b8732136c0d881850a5643b42b9801f098612940ea808b068215cc295857f09a240bc2f28b0b132e05e40af84d2868316fc2b9852b003e43b47c690af09ce302412c8dd88117022c2df81b10a5643b42b9801f098615fc268834101e60f3c514902f0bca2c2c4cb804702f2057c3eb87a303da169435a8fd504b2364c1b38245023a0ec21e7c4c10ae614ac2bf84d11f1a42bc273888f07d630248538259070e2a1c2ab877683ab15cc295801f21da15fc26887371b7e0f4c11183cf1f1a42bc3598df51b3e1f645878d5700be3efc05e845b140609640ea44db873214ac8768573003e130c0d684db1ba217c426d86c11ba1136e0d683990a5643b42b9801f098612941c884db1d11129625286c1827e44bc2cc44a5a25e06146df868715520f0e3608529124106161cc84290b0a13640c283ed1ba20f1471186e7036203d481e835106ce437c6238d7919960e06252838107851b9e1cc852b21da15cc00f84c3030a37440d686e70be30e442f88e8889872cdc2ac8177098606c23bbd01308c106160c286e7a25e38c20c2c5730a56007c8768185035a05dc1c88e89166e136e26d85f18b7e351437380ec89b715cc2bf87371b7e136c1e78f8d215e37d20c2c5730a56007c8768399036206142618559166d06161cc81b10ae214ac2b9801f21da15fc26881850b7e1ddc81785e51616265c009817902be03cc26983410fae1e8c2d286b51faa09646ab8339070e17c419f86c5073e1d9c53f85948faf130405e86470fae2d345ee812722a2107c11d86710b6a17bc19c44d387121ad42694777827e1a1c3bb8f469bb337641bf82cb0c7d06162b8852b098215cc00f90ed0afe134439b8dbf07a6088c1e78f8d215e223c359867d1bea136c3ec8d9f0682355c19c8b0f00be0cfc1cf8767024e1cb405280bd1b7205a40c24df582f610844ce4dd9898215cc2958f9508be404c4bc82c90295136e2b9852b0afe13446df83d304461acc33e87d909b5375e1a791b31a3638ec27ac13f0ed213d46df879b1cb136ee6dd8e669ba71a941e58a2886d704fc1b54dc38caa46dc78b4dbb9be644fa6d9c2c31d9d36860a482229b3f13446e8822307d6432a6b2c57102d637fc36386871b7e04fc6e944c3898615cc268841d01a2441c0bc86851b3e36620bfc0ab02fe1cb46b24d75898a35d2315c65704a218aa350c5810d6a1a826cdc56f015e0a843974d958932195423a458b8caa162a364c28917ed0a060b685710d923e6c1b682810dc90e266a483890b69364e2b98dbf0bca40bc09a83389b0316a425c8af08b8b13142e24d658ece38526a2d1531a3926264c489288f473524787458b8922162c7fb4015938e00522c5c7a30b1534de02484109a1705b4367807091b323642cb43fb8a42123c1fd46a9981212ec3544c898aea2f721b5d1af06d63a743924c6986ae4452620d157002925664ac917d1f951ac63588306938b0af47098333216a276c1288dcf13892fce1508bc287431cbc6eb83a0978739b478b4445888a031a5caca45067118ee31d8b5388c611941e38f3a806715d40194843908646ba550c1d713ba1ac67578304895312a43584a458a36373c8b8436b86d646ba038c6f900e21fa21d9c1650fb236641d9464983ea090a31dc6490c7528fe143827f014a0dc46fa8180940b166c30690a8926712a477349319786305c26e8c2092572eb47158c809213058456548fb806e459406148eb947e29141478a048443088461f48d98a8e0682092c125130d231e0718e569163038c6ca47a591b22d4c45884a1118e24cc37f81b5126243343d248c78d2624240b58e311c7237fc8a09133067e0d4c47d86870542))) (q (q (ReplayFast.packedGroup 6 0x3a9443440739c961ea43b687251c961e74078807281af02b4038802b11b621d445980a9055a05ac39787250a66380a056c02b015a15947258e470f521db406b88d10e4a21ba06bc157015b01c41cc81bb0056236c43a80a9055a05c44858def100237b429983a080e700ac82188a4805700ac038839900e615947258e470f3a02b40da88ab000a3614067886e815b00ac0398e4b0f521db43cf8d410efa1e746f985651c8e3a3c6fb86f70df63c5c722890d11c214dc362864f120e22f432281d711aa281c7f587a5084604bc0528959146e2a244828d1110dd01ce0158071121605b47b886cf1cce38bc47687e906a61cb473087e111920db40eb824b05023f7c49a402b80e20e6406b81b5015a00ac2b28e4b0f3a1e7c3d48df30e5a1db403980051c8a3a3c6fb86f7114622d4453853b06ae075c3228a3f182901ce01580d7015a01cc72587a90eda1e7c6a0879d0aca149c7228df702860af40c083a3067e0a946348aa10d461e92152c8a32246219a0c0c2a9227221920a1c8a7224621aa039ce4b0f3a01c41cc81b500e6448c74788b48057035c0568071073206d4459816b0056001449a88750daa191488d91231f1e0cfc1a783530f161cf447688c90fe20af446a81d70dee3f5c3d285330d6102b60388399036a097c1cb87070dba191461281810a4e392c7c3879d1be61bdc37d80ad0d9600143fd87fd06d6050a0c0c07111fa393445940d782ee035c0c082a507223a2407182b4867b191442242b59c961e746f98f171d1e37dc4748ea9125d0a960c080d71c961ea43b682a51c961e746f986fb0c9e1bdc36586cd0d8a14dc74787a90eda1e843cd879f0efa1594293825f00e23c5c72286532262191415a88d514821e9447c88d71042207c1a490fb1fd62d3436180a512461a243d586e6856b149c32288d5056a17ec2fe86bd067e2c5434390db03ae1ee401f8fea856b191412f86711e6e048446b8fea854b44bc1cf418181ae055e0388399037637bc056ce4b0f521db42b280ac81af05dc038815701ae0e4474480e3125a3c5c3f8876d1c8a346c46488ed18d2075c7548687169a24d44e08de281af01c40ab88011c6224d436a864501ae23547eb818110020e7a0eac543146d06063b287691be61e6c37d8f170d86193c5e4892c81af01c4400839911da035c1b08d1b19420e243b2819b1be644ac5d9415780e205dc1cc81bb10ea37bc1548801074614e474887650ece24b449a8df30e5a1bdc0a9853b152a249a06bc39906c244bc66440d58cce049a056c5270d2a0e7c1a4833c8117119c45440718dfe01c4015808b0d262432045c3b100e200ac0ea808b11de0ad406a82a1054a46bc05688ca81ab01c40ea808b005605ac3a0892f076223bc15a8341119602b446e8d9b15ae24a2056c3570f4a00ac0b58741125e0af441688310ad6148c6348aa11eca1a1c3c58795027e03c46f98f091b0a1ccc0c086e11f2e1bdc32786530ca2033406b80d502ae1b2c87c8813124224a42ff80ac86830d4c1c041d580e200ac0ea86c106810756038802b10ee01c40b587090ad600ac42186bf06a60cfc0ea80710056148c2b582b5057a232c891878b15410756038802b03aa1afe038802b0d7e21da384c08b10e61b0643080708d7f446c03842b580e200ac15a44cf83de3192038c6c10d7e1c24266808b0f4a15ac26788b51e6a12dc486892f02da1b3c733877f00e21fa48d789290a7a15d432380bd1a611c26360808b0f4a148c35f83b111de22d447f84b7069224bc7ed8f170bf61fc43b68e45073a232c15091af03ae2f944908dc3169a24a2360c6c10d7e21dc45a816307620aa48d88e15178624343b287671d120e446f9872d0dee1bec29d864f152a23bc4978b4512511b9e1de84408d831afc43b88b501161e942b582a9236238545e188ff121a1d9461d83a102ee37cc362892f01561bec494864f0aea2aba35fc08b1bc21e922f8c63f08bd0ec61a7808b1fe61e921cdcfb10709022e37f808a86173d24618408b876238c41a9834f067e022c1cd8d690a5615cc2668f910cde131c435886706160c7c78345e5916e300a2ccc357229115265788a7489eb02d46ba44db80521e22269c50d17f1129610c89e888ff009c384442f82222c7a0e6c5d10399060e17c909e828b045c5af412f89622fb2046c54908fd00ae36385711c021fa43f086e5094a05ac69084f90a7a10bc8a087ef0e76063c07c872d030600ac138808d025e44cc6f0814484a70d5c12944b386b63c2a037c03100dd12962b8872a887b0e2c55343cf80ce209a1e1c48f087901ce43b807310c90ec61cd808b1ad2133443b43a5812a39c21cdc08b10b10e261cc8361225e304a1b5c34911510d06349889482b31ad40c240d19b4e1052045c0d10116056448686931169056604580d1035a24348d88876811703441a088b502d60e640d88833105e022c3a0892f098624a41b5834906a623fc46581591b3646ba1b5c0d106820dac45a43819d3235743b286011e123614884892082b30af41ab815886d738ec2cc84f5073d0d0606881ad10ee20cc04585730a560d0419f834906a623fc46581990d4a18c488a836a868303440d68877055205dc419882f105a20c429c83a3125e1d943b38769166e37cc396877d0f3624a437b86fb0ade02ac29d85370d960604882813f0e6e) (ReplayFast.packedGroup 6 0x1e5e11587968b6f16dc4b2462b8db218aa421c4a112a1144e118884289a7144c269478b88b61e2a463ca0b02dd20fe8448b528b17006451345618ac2162a2f1c2190bc501d624680748d53447c35445b181a62be2166c5b10599023e287808e8ec32a3461a43d38ae60f4a21ec163087a3a220b0c38d03ae3f0c6cb816083f7284c0fd816182c23c9205dc41d095a400c68c817502e602ec011475d8eba1cc63678eca8dfb1e743cf8df30e5a461c37b453f921a1b3c76585650ec2398439887e90a7e1bf4497864f123e20fc49488c710ed2c9e3f2890c9647191c05e84c5119d215601588548f8312e43e04b1f9bce474a587c0b9161d2c5632d8670961f132c8e04af78056254a1a1c1ab06852bb60e38fb90fa12bae21a8670831306248c549bb805626ea56dc02b12a92b5e7a68f1e958f01646a94a958ad22a52499c9330cbe12a255ace67120125460158950868b23bc1a288fe8dc705ac4a4422595d6301c1128be887972bb43718b54830b0f2c0c2499582da2652557c421016e322251ec4c1147a2a2632f8af08e8316141a944c38982205c48c881b115a05ac5448d691b762404261874112252aa624e8c26954f30b4605810915ed2a562b689248f6304040838ada820b041459e471f8f621c7a544c919150f378448a4a7f8ad23f021afc90f12261b1c1af4a658912121c28185430b2d253e32a894e93bb0fe449e847e915322a44ee47958b362992191c3230f2929d62ea827b0c9929962d2864c9483187c13b85d5154528fe0a38d90946704448ac4a1b942a05f24f4cc8d179e137464b49dd99da2c941fb8ce493ab27744ea89e8941305748ab49dd93ba2d024f4cbad01f632b24e5c61f13961efa4eecb6b02022e124eac10701f22ee212bc38b04ad09b65308a9904da27c24e5c6d50f5926f613d80911e8520a64148a98904f2d2c5c184dd1719082e4138b1316d6041465642078416081c63146df822626f233cc6790dbd270613a89fa9257284c50b8805900a24aa4dec05d03364362403c807195e32841168b128ffb1ff461f8b13044a32ba4d8c19b2259228e3f988a3162526ae0da8c1c9343001c4ea482184be09620e5c8210395185e08e8ff8894b16dc25286171e55265e04a82751f75228e4518cac92c3021c3f3c0550fcd21ae43591a892b3047460e492384be0302482c89d00d226ca46bc54722d1082e103820b187d1ef62a287bc919f151c7b546938c5e1a4a45ec4971b810b4e83782d2915322a467383f9164522ae248897a91530fc41f98b2685bb0b7462282df178d0b7616e82e917b50a565db8c6f052a322a0d3c52b034d229e855897f0cb522962ba8d288417082c58941cb83962daa451c0ff175921a60088009010d209e434882691371b6c85990d70d060c247d0489584be095a24bc583092d21be77f81a890db17bc32d486b90d62ea41448ba690d70a2c53248698212040c5c248678bce173c30848618cfe152a42dc4ed0c4a368c8cf4859974a2ec41718b968fe71fcc592810115cd211612185f321511a8e3518248908700ec4e548318fb20ce2416c68d094120a600189f0904f2b7c0838b249043208456f80f915cd208607e81031681207e0848c1890132b1455a84dd1465201e4038b27044e333a403c22b04522c6a402cbd9051a0a2c5de480184de33d23fec7fd15fa08ac62847fd843e08745934207a37e08741038b068ff72fac1378c1c8feb051460e472794fa36f474981770e4d1e5e1fb87968fe7042407e8bb88faf048460e47d584ea1d223d9c19b17e1100e2018d768eaf01743ab4797805216ec6938fff12c91e56192851a8f1f0c94868478b8ba63d6a3c4c9b7137a0ef44d847818b7625923bbc62722991db6438890f00d222fa3b4c769019e036444d476990f6034c4a747678c3e368c065825c8ecb368c39347338c4e1b6a397c02b0ade15c44dc472b800a25521d3c3a712991c965048e668e13269c34689aa8297052c89b90b88dcf0484366d19b18391b061368bea8d7f00dc8cb46a3806e3c1a34ac03f00722582349c0af17111a261c791888ca7286c5224651835637ba2fec59f232115ae62982dd198914e601580a9015e2262299c70111b90ec61d48828874722dc60043a1817a1e3a1cdcd4907350e7e1c683ae873b0e348c443898d660b2c76e4185896206147d243818caa124c0698ac686a70d4c37f802b0e02245a1b6c02b0f2d0d4e1a989351cde23b21b5c3451fe50d4e382802b123239bc4714349994209b4623433b8d6a0cea19ec6a306790d060ed8a04856b0af455042ad962632b41f98caa855308cc33842a5877a3442140c6451a55092e2d480e317a5072e58980f7175906063238df882e3097c130826317d63e8c5ab41578d7232ba06bc42f01223eec12040ad9f320a1a039c97f215101c67138d76805701c41cc802b00e602b40da90cd1166201c45240ad80e202b406b8807028745fc48540d7805601c446d87e511a102b6039807106d205dc05683911d12038c06b82b517e624b206bc02b00e20ad446d40ad815a201c039807110020a841ce87651be61bec37b8f170c9e14ec4968d9b01c6348c49340ad805601c446d8809100a233c0e585fd0a4e392c6fb8f8721f639742dc879d0eb237cc37d86f70ca2194c14886cb0f6501ce06b8e4b0f521db4056802b00e6)) (q (ReplayFast.packedGroup 6 0x380447f42b387160aca158c7010942147c73e82b08567128428f82bd0f760d546e38a1f13b616243cf8d4105661ac481f91d120d601140ff814d02be373a159c355057a1ac41c58e13056a166400e8a5c8563005445a42818502128214fc7e10aca3902140c7011ef22c9a0a9cd9d0c56054a063c0d707ce3b0a053c1c91d6d01ae51c8286802b161400a80a70376031c140896500d50a06053802b0b0a0054725879d1be606ec6f78ab483ab0104061415d875a09220a9c1db0b69035e2688674814f1c04053815301ae05dc00a80c71d0e21dc47f834506d612842938e4b0f421e6c7be879f0e5a1e746f98759106620bc2b286f70df614ec32a870d03aa0c5c59b829105362622053c15302ba392c3cf8d41014e035c7258833105e005443b8e89019a05dc2b28d95125e2cdc49480ab0aca1bf20aece8702a7031c087ce8f11dd035e08780d71d0e1c04486410f8e02035c0878d3902a5043e0878b270622136442341539d8e23fa087c0d70217161c25040d7818e1f94470401f8246103200ac0d7003e0054063802b11c623cc763890102ee1b54085810f1222149c1b58e4b1f0e24543ce879f1efa15ec6f9872d0d0e1bdc140853b0e3a234a085c0150056031c471801f11e6244c01585650caa10ac23886fb0fd61e6c293836b1efa042c48a40d781ae005400f802b11e6119c48c40d7818e005401588e2803f005406385650056238c40b881b003e3a246f780cd01b6037c0718113122619542b08475122212544878e8712323a041e483c50046053c1648ece803f00ac2c6801582a6031c0d580150496007c06b81ab071a031c00a87010aca05740ea8655085611c437d87e90fc2471441789290c2a24820eac467125d057640788ff11f23b6c23886c711ea12fc27940d78e02035c47884671219005625c81d50a2e057400a41d581c637f462040d783aa19542b286cf05661bec27988ff0fd21fbc34b87e11c36128470885250d0e035a0eac8f91d8e241a00fc24b02a645dc328870103aa007c4869051163e158a00fc0c703560e3c70487010aca1b3c37c87e90fde35043f08e1b0a4a029c14f852d0f86007c1a1429f9cf22482053c5650b0a12847eb80a709c50756737892e82a7031c405880d035615940a9838d0b463b6c474842b08e2239c25f88e482a7031c2b281530e0223bc70087e90fc21b1c405880d035623846ea816d0efe1a1c466904f14fe123425081d511d2038c3e0899901663bfc62041d58aca10ac23888e701af388c06b41538e0223bc36381ab0ca242048bb8e0b11c2033447486f9132a1fa44738e6116461cc4466410f8afa22c42848d1882171a1c84140d791ca23d47638902818f00ac063829f01ae042c36e810f1c961e843cd879f0efa1e746f988710a4e206440a817704be0cf43d286f70df614ec29b86cb0caa244c0a989110156127c7e3843f1a221eac78c410f818e00ac14f810b03a223cc06b881b102e05dc2b2833d0f4a191408789111c9610ac3ce89131be6038c18e862b0df61a6c32781d505010a96186911106110a7e06387e500562402056cd77015907be0208a8e81af035c0bb802b018e234c2c188171036042c36a81ef122a13442bd885f11aa272c321865f17aa0e1448882c5085618d448983e50912066c0718be683df1b5401580c7021a23cc40d881702ee234c2b285851c961e743cf87591be61df437b86fb0a6e193c32a891302a62444057829f0a86108c7d48bd5070a0ac474b88bf03de18b48cd8d2b0376066c18e869a853f28dc8d18871054a243a0f7c537087e110424f849b077621c47f6890e821f149c2be864302a634ac48986870caa11c437d890f0fd21fac6a0879b09be3b5c1dd8fed117d04361c88f2c8217031c76640d78056031c469917f1201031e3808e8f018e0e3459340c783de0d6c06385af03ae035c5028e8f0aca20cc593887702c2149c75680670f3a1e7c3d48f871be6350439186fb0dee24ac29d80b71252127c055810f0526042a06bc38f03de0d6c0b1829f018e0cec3448c3703ae3a3c4198b271b3a05dc63487bb1d12371c85d839b0b96017480585d70e9a1a8a063c7011d1e23740f7835b0aca0c6429f8177071a16bc43b8ead01520a8c086879d16da24bc6f980c70dee1bec25586c50c9e40641c287c701ad0c667478fb7164d0a7e160833683f7190450341ef8e0207bc747829d071a10f40fd88cb10ee3a7c47f429d9d1e2c9a0f7c29f1d1e159438081ab049607bc1c6891b0b463b6c4978b0f08e224820f7c29f0e023a3c2b2890d119605b4380896b11fe07bc3678e670a4e413c1a587e90fd61fb47608e350e96180418c892109f214f420c8e29125e1954215846d12520a7405e864714ed0a7e74785330e0223441aa8e8f0a7e0e340fd88ff11960a7c26748d191a20e347db81fb1d1e1c0447f88cb069631aa468ce8f0aca289c72388d0944f1c048bf890c943735c48ea49e7871a246c0bb8b650b5202de1c6891b02ee191c59b90bb016e02fc519886e9257075c1ad84a114be344c550410d81a612642b280a9054604323e2c7e114fd13ce47c84f311ed043e24f810e8f0b1f14495410b8a4e075c0858d3d00ce04fc4f38785061d24ce2ba89329417024c50d49bd8842303a053c4d9014d25968978fb2834f15cc0d34951822a26f248fc25f1745) (ReplayFast.packedGroup 6 0xedc00e852b0e6e28a42b984b51ad243b417d830309162bc40d881930336197c4fa806b1f9d092e0158bd3019a3604327824b002e215c41b8f270fde1cec8714021947a1c1c00bc021002e01cc1b685ad0b421934831825910c61a4c42e4259831e0ed46a18258804301cc0c785a9076a003c00e857904d20a1406040178a4e003c010801d002e0d64747884d002a393c41c4269831e16a41da83b904d10a162568a890edd09a62bc8268831f00ac0c780f1050a1c1442b4285831e0a1451e818f0e0a2142142c18f0b5212d4578864f050a1c14429884f0a6f3c9c3c68c32850b16a40c784b515e210a42d086631319063e142818f01e200ac29b428590aa063e085882a81e300ac37f853b0e02215441b8e4b02d61e740789123031e0a140668bd28a771c0400a86ff10a914de74788568a670fc4598428580561fe2134c4ab08c109662d6801d04b209a2135c26b05070a0c1b6415782ae328213cc2791dd505c68cd8c1d17fa05c46004269850a09a41b64525883e35f422f451f86c2091a1b6c36d11b6147c74788dc89f7347c27d451f805646e2204c2651922325c35c8c8687ff0ffc204851a89e7023c04c805f01d113be01589b689c7018c19144cf805620f2259c1c71f6111de05a84210d75119e4e88a0f10fe0dc46e4443f887e03e40808b7a887f2ed40838b3e879f0f3c592443d802a0d4a09bc1371b610d66380835905390e761d6839c86b31c0474783590ca20e2c45a816b1c961e7427985e486b33a3c03985330e0200542c281b307163a3c1d78359087e300415588768833026c7d48d510ab50e763fd8476873709c45ab438984e6372c547401f803e104a038c2f900e10d1e1a38a8e83f341c44fd9072821f3ad4517407387361c0438289350e021c14087839b00e60ec4271407380e6043c1c4896b07361c141d8838b1fd20af47e481f912f21e942e288b31cf6249a1c4c3890736043c38283b1099d0e261c4839b06df1c141b7439b802a1c0414e810f00e63a3c38287010736042c0fc829e87370ec474787050e023fa414f410f86a61c040878701053a3a1c3808389116a0e243828701053e0e2c0b585651d5a1e742798ca8871301cc1d8839c86df22cc3f188fc866f002c010813910610c4e2b2895a857f135c0af82bf17290a7e49a88ff1ca222d2129cf59225102de0ed81d91fb1022e8209013050d01ce380870500e6022c14e893481170a7c045807306260ec47f481b304a6218c05b429f80e60a7c00a8934853f01cc49a80730a4e106445a408b8e0a119c04580731269022e04583b11fd200540d9408b86a601cc00a85650a4e0a7c045894286671d9412e42d1978e313426e8c5685030b9416882ea83eb1ca422f827b1ed107ce03c907882c335246cc802307060b3c1cd40738e0a147c1d8836f00e60a7448540738a3e0c4c1d8843d071a01cc6e387bb1c260e2474481f3049e03b405b85a1001e0ed425940b7871a384c12783b11b8e07cc74480ed03ea0af47b2838918d23f2448d817703ae0cdc27790bb0bae31fc68440738a3e0c4c21e83b102c20d041c6891b02ee00540eb857100e60a040a4882b10ea02dc2778a47124e181c32f85b104862d6c49685f70a490a0670087e90fc21b1c1d8816106820e340eb8305061e0a041628687049e0ccc85288450c5a279c7fc90ba8a4b257474540738942297c346813f00721b843dc85fb00e510f61d8843d03663fa221ece8f087a22ca28fce8f06a5094e00d81d707620e2c15e8c690f763d94343813f1bd21284129817f21321a940a485a909670ccc3a684b28a230c3c09c830686271c1418985111112261c00a8ffd12811446382831309f20c4c7478887118a24fa27cc01511910c4e382831289df0e3448d8d4907360b14803431389de005418988b7054e21d2279c0f10d22063a277c1b306271c1418983b11fd20a741a984e3926a133e1b7890a873f351c85643138e0a0ec41cf84cf12be261c27189690f0a304c5fb83130e49138e1d883af071a0daa267c39f087f3a3c465439f873e10fc14e88fc887f0ec41a58c12873f0ec41cf83b1087e133c4a2843d1349133e2b285271d1e0a7c4a3443f869610fc5ff85271c961e843cd86c314a6084c5fa4125853a04921b7c57106dd12fe085836a893f34b47fc44758d1a3774700446da17a0c1a0fdc59d03b607ea233c29d06a50d0e1538b188037006c00681c3038e4304061864704fd0896112834315d208ac5f7444183fa2e6219ac6c70d1a0cd44d1443f916610f489d89a4887b05ac3f18811112110662b28e8f053d0dae49f895f0fc6261a1a2c9850a210a7e14f873511250d0e112821f043a2bca19ec6551585022e00a808b11690cde33486491b390cce48d866f0cc619a43038af10b6a0e6c6a482511da50c663338937212e1e4218bc91b203501c617b807109dd07e61c58355123607e41298bd31b02044c32f90ba83f30af419981f9002e43aa0fcce1304a2093c15e817f062e0c141838149028e1a940fc43179c26093c50f891b03c2078c3ec89c4856b0d541c582bd12f2384c48d8fc9098a171456882b304a635c484c42b388be293c23042b184e232b20c6c01303190a7e89a858885030c3c3ef827e8217042c38084a1050234543cf829f11dd0a0614082b10e0212842b282b31a2a1e746f9851f1c9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23360d588c58c861c1a3c3c5830f0e070c011868511891ed626286430a8a1ed46ac807f1fda116c465c12d117b06ac38347b5898a232c2aa8647038622f432e87a30c0e28dc3da8645016a036c09348bd898a232c2aa81c30b0622f428b85190c8a02d406d81271a7e2f1446688d18cbe17e2466c6470baa15642aa85450c6e070c2eb8894917b191c2ea85550c86070c45e87b50cbe28da45ec4c5119615642aa85510a8a160c2d38dcf117a02d406d80a303520ddc39948cb8aaa151402088c58092118245ec5590aaa15140e181ed0046218412388bd0e523da483b842f034122f60e1858100e23b3a430c2fd05e23b3a3dac63f07d621822f0c5bb07e217843da48b58b760fdc2f145ad9cd2193210ac21518c5097e2d682388183097c060410f84be043a12dc25f04b522ce12f8ac08317097c0c545fd84be17f2458c25f1885106612f841886db097c772408b81160db2007c00f06d912ce259836c8c7718ec1b641f984be07e21c4c25f071111b6236836c915f445c1b6416182c20db20fdc1fb06d90d061a0836c83eb07d41b6401b80360db20a9c15306d91b3e367836c9047208c1b645c58b8a0db2035c06b06d9226e12f8a1a862f0c5c1b6407380e60db2152c2a506d902b6056836c821b097c086479584be1e52449c25f1ea5224685d836c8d7f097c35f488d84be3a9a444caaf06d9221e12f8a6a90df097c581486384be268242fc25f1395095e12f82568473097c11c485d84be278242bc25f14151c9e12f872690ab097c4de444584be1112429c25f217d214612f8f3c909f097c44d480384be200a1d0c3a106d921368e6836c830306041b643b387660db2354c6a906d91d4e12f87529097097c551484999120db2423c25f1e19211612f8a70907b097c512483984be30ba41bc25f15c520ce12f8aac9063097c55847a784be1e9a417c25f20b520ae12f8d42904f097c501481b84be3eea3d6c25f0f5910be12f842e9033097c50a458b84be162a40bc25f1401205612f8d6c9027097c4fd45cd84be1732407c25f21892036409836c8ceb19d41b6480ba3920db2400c25f1c191fee604836c8ff3097c6dc47eb84be3ad23f2c25f1f4d1f8e12f91468fbf097c89e47d984be3ea23e8cb4d06d91f1e12f888c8f87097c7e747c19d720db23dfd10d06d91eee12f90608f57097c86e47a984be1efa062c25f018916ce2d9836c8f47097c4c147a184be27b23cfc25f20b11e7612f8f1a8f37097c6b5479984be3dfa29ac25f0a691e1612f8a7c8eff097c53c477d84be38b23b7c25f0f8d1d9612f8dbc8eb3097c6e6474984be1d223a5c25f1ae11cd612f8d7a8e63097c6a8427b84f60db20ecc1d906d907860f0836c83db097c0f6427584ea0db205fc0bf06d909de13b836c84a309441b641d783ae0db20f3c25f03cd07a612f81e883cb097c0f2425584be095231cc63906d9191e323836c8c9b097c32640c984be0322143c28706d9076e0ed836c8c8319041b641e383c60db213ec27d06d902ce059836c817302e41b6424f849e0db2325c64b06d902f605e836c8e5b0e2c70940c1934203042d0809507091c9676f80228e472a2c54c826114c11c7656789e904ca472c674410fa3ae043a386ccd10d7233d237eca83159e209c1318bcf09ba32320abc1571d051be600a88868da72b3c413827117c633a426e8cfa89c301cc15a836c877333bc627826f19590dbe3318e9a83a724f40e942b5983a2fac1378c00844723bc46f80152071050e3128526826312b405bc4e1016e1b1c1a9870502860c4437b8dff0fd21a343968e610fc2128415a81311215050e05b836f00e60db405b81ab0e0a0ee41d7833f1da212840a1891b04450ee61c683b8816f1c1449a400f801e02da259c00f096518ee007863a82c3003c0b04153801e054a063c00f018d1b3e007916c8d97003c8264317801e0c5a361c00f15d902ee00780ba830b003c0c246b1801e22f234dc00f1061125e00784968d2f003c4374695801e1e8a0acc00f02b117c600785f08333003c0cc43b3801e0eca342c00f0d0918fe007863e8d27003c3cc4691801e30e233ac00f1b391946007900c8c93003c34d4645801e3bfa2ccc00f0b3118d6007914a8c57003c7624615801e31fa2f2c00f1555175e007899c8b6b003c60645b3801e340a2d7c00f0fb116b600789e48b53003c7a245a3801e42122d0c00f1b31163600790248b13003c76d4587801e1b4a2c0c00f1d15158e0078e8c8ac3003c6a4453f801e1f4229dc00f1a95149e00785b48047003c0114223801e06ac1c68e371db6141c11144e1802a149c38283591cfa0a7a111c695044512b6382892712520d6400a88f70fc622ba245c56922250ee6039836d121605b46f243b786b20d4a1dacc51100232ba0dcc7910ce1062e095818b03721e54338434780e60d1c1b6434d80e64252173c02b12990a1668e8e892121099e0398266849728c4125826884ff15e481a84f084cf099c1b6419da00a068c0ce8d1684970bb4173824a84d328d457a425980e627ea125cb711935063e322836c803b0074015881681e3071c0e190c11fca0db2010c27f151e0db200ec1c7038601cc1b68a8f0e0200742d9903509c20d3200ec70110961c147478848802f003c0e38fb8801f03c400b87070496008400b818f0b5216041da800f0772) (ReplayFast.packedGroup 6 0x30b40838c0a80d716140358352818f120c244819b12f101ae25a806b1e6214ac2b98011018e0e946b4870509a200ac2bf81c70286052404d80e720ca453420c81970336160431a85b5020a146c4bc8db30e6e1a7481082f91b6a1b2c82983cd007a213445f8b010c02243a0a4c4b50912196442d8e890319050e25a852b0ae6071c31886a5028e052451486cb0bb6050c244418d818e12d42b9870509a200ac2bf81c7031a20cc42d814302ee075c0f183650ac229b4438871f01f710fc5b48bab01f6328a0c6cd690a5613442bf848912ba065c28d86b701ce18d20a1c8330cbe0a1a035c52b0ae600440e385170a2a0f9c1f2806b0aaa18a423e84251b463c941b887410b022074318852680d70f941f385170a5615cc00884b51ad213442bf81c700d6050c0bb83770ab606a42b084811cd20ae42ca414384ba34943139069090d01ae1ef83e70a2e004406384b50ae614ac268857f038e002400c809b0e161b0c2a485bf06ee197c3cf831f00d5031e25a8d690ae6071c20e82b3211642341e88143018e189c2b08895111209720a1c4b5083a42340e38d531e6220c404d80e7229a066c0b04011896a1c1447780110aea1bfc015814315b622740b58f8f0e7a1fc437b86fb0d8a193c3e984f30951050e25a80110aea107415983bb0dfe00ac2b88143104a210c2918fd109bd050e00884b50aea107415983bb02d615c470088110fd221cc6a0868d0a46137a074c7c50fd10046008802b0e0a06c425a8d690dfe03a44388379028606c46b487a510e2026c732912d1b6e439472d83d5031a1a343908aa711ca1aac3d782ff042d0de60a1809b225a439442686ab13222a9a0a1c7551ff603e607c81431672041c5cd41438202457a008c4b50e0a06c437f802b0fb2463c0a188310022002404d83df0106299432f80f7113222743178c1c82871f643cd8c4881d31c1437f80e902860de4732866900d50de633184b5036229921b7ccb91a0a0a4463d418d936626e44df889d12ee24145bc414391c22292074c6ff005612d47c180e90fb21e8c41883e707be35dc4158b7d090e03dc32e8899113a194c3178ce881d303a425a8585038e050c1b7803b0cc634bc0c6854886df3e0c37f802b096a03dc44c889d10f61b1c0b583791c021fa421688730ae614ac1b7831e86f322746c1888b095e069c44b8ed910e5050e0eb835281ef03dc59285e70f6903a637f802b096a071c04d80e900be3cc48a681430c0e075c0a9837909aa03a402f8e650b9e15fc35886910d020e5c73981b10b2d0de629586ab132206c46104143896a026c074805f1e624534732837921ca173c7c186ff0afe071c47880ad034e320c0a184b3234217a44bf854f0d62164c3d2814d126123c62978ac911df06c46b448e98cc6129a3dac7b515c906660ec8286820b18d4352819881ef03dc08248e796522c4c1378afc91cb25b424e896e8d8330043608b56914b09cc1c4918f00862292470c61f0b92193246fc13b0611203e40782768bbf17542ef48db81361f0c3c248d78122017401145e180521782469c5a1070d179e2f3898116491ec63ec855a8bcf26043d841438bce050a466c015133d232e3ce8128917b2004093484f909e2b5c041484f80a62b1a406c6830db5194e4398897077a22621a2c209068a058c32947b5820203ec56e40f781fe03da082cb430212041207ccc0516b203e45d046bb9afa174c326464989963dea2e2c02b131d03de4c08b4301ee2dba0f7c65f03de09aa2d4c02b135111de66f8c8b04ca32a21d0cdb31df20e4a071c5a5083e16a206dc0db0b8a11dc1d081ad01c511de26285c50c8e02f43de80db024e1e1c3fd81c30b0615f423b86bb0c8a153c20f87b51b062354379880d0e5219242f783fe8f6b1714354c1d7087917162e286ff0e021a1601585f3802a245a2e2c0db098a070c2f981ab141204a40958685098a036c3c381c30b8a06843a5853111ad17ce26280db0d52213c2f990170f6a04aa427c0db0d52213c3cf886a909f070c26280db0f6a2824094812b14ce1a1602a86848d53036c0e184c50f0e1aa445e85c48f6b06b438345c5898a04a405a85c48f0f010401d81268d5314c40f485df8b9e19c22e2ca09117514762fc852681b7036c2be857508521ed2071c0730e0d036e28e80db001614c407180730b8a1fec05e8555083e360c135914d15a636cc0cd83030d52177a071c51d01b6002c298817309ae038c26285830e9607a4292859b0b9e2c52298c5d503d2191a06dc4c50386037c34280db0046012401d88cd08c5147621e80df01b614740eb81dd0386008c0b9858309ae10640eb826b02261b3228ec6470c86131428e8fd30f7600ec46f451d8cd2190c06d80df03860774011886102e61e1c27f86370c8e160c465845b1b623fb4362851d1b66213a28ec51d0c8618b409f81470a621c1401587a512fa2462465c6430f0e1314469852f00fe232a469c7870386190c06d80df03ba008c46d84c511a608c446fc12d117b06b445e48dd99522e041318c8a91b70c0c0c18ece91a7036c06f802302e613fc31b86430b06234c2c08ecf1b6613c416386db1b1d234e2828503098a3da42aa865f0bf219dc31f47878c8610a43c381171f221ed609887068f0f037c3da80db098a234c3c3844b119b04b40d688cc91a713142ba845d025a)) (q (ReplayFast.packedGroup 6 0xb6c5d2885905aa2e5c1748bbf176602a66b98d6705090206382800d00be03d426080071146020c02b83d501020814007808f13aa09d42bf80b101ae2e9c50c8291177a189405440d782020a3c63940b180ae191c214857f175a30fc54c8cb118c6170c0e787470e220a6c3198cb30c2602a62c9886d0fcd020607a8080811f003c323800d000e1c1407a84c100421d040eb8081811202a43f98b12801f1304003800d001d017e260800d00be001c007405f8c8e208c3a0400f81ea275435f88a2801b001c26089d5001a197c0038a4f1009003602f800d000e34cc1cc86ff0e0a03d42ba84c10afe003c2ca846508be3c048bc874912460e240ba874b114e01c4311865b01020f8411d8f8a8103247c0ab407195162a641328abc80bf003407a8575098219a4307800f08ca3c043d08388801f10843ec80d6801b1bfc1cc8705001a1d0444486470a5e001c07a8575098215fc00d8823001e0604302860b00e206540478e8906ca1c7c02f80fb0d2a0b1429d827508da0c1434e906b010202c401582a7117d02c65d58b1101fe328a047c57f0dfe13042ba83990e0a001c2978647111200343a080f50036208c00781810c0a01c430586450726023c4058693218e107c348408f8afe15d4297882300e20e4c0ca808f06420c6c058825d0c4e18a4855824d0ab609d4636830c8163008452488610f92008a047c57f0aea14bc41180710726191404780b11b8a1acc31d86a71d421ee413a886a8163191415f83390046053416087c914be18ec13a8a48811f07fc198832707c641ac28d84d51d4101c632286971a3a14fc2a985570f92117c8bc840b029a24240fe84e3065a1acc750400f81ea0e6400d88890e0a00343a0864710461914003852f0982198c0078f251a3a14fc69291b500ae21aa007c6451a6614bc07a85750afe065400780231b4e46d402b80710cb6189443540718afe17bc28d805f1d123494435405f86ca1c7c549400f8026135c0408623139a1052006c8890c8e001c699852f073203d42ba84c10afe183c0f9801b00be1b44011864509ae05cc311865b10da3ba2003c39901ea15d4260819703260034323888900e2006c02f80070a5e183c0f986d10046135c8a986591a523b8468c83c702b23532003c00d0c8e01c402f83990336064c0cb80f51e96003c3a083570b26001c33181871099003e04781d7001d023e07a864700be3d2c4448287048202c4351400f8e0a03d4323805f1e96006c2ba84c103b6003c3e0808f12ca0cec076803322a60de416b40ed81ea006c2ba84c10afe134429580070c4635fc32d81591aad023e0768b1c801f076c323805f11121bfc07a84c1001e023c13a91531092118c4bc83d9030640ca007c575070a0dfc2aa86d70db2003c68683d303e903b665081091999017e05f8198800f130432386710c1a181c07a801b11120e6400386a90041001e1cc80f50aea13042bf808f01da001c02f821508be0f642688d571a9e156c3138690842b153c20f8da3092e149c340897881631834119805d004203b4047c06b006501c61cc870500e202a400684c10c8e0a0c0cd8b2080e3164c07a8399001a006c2608647050601c405f819b032615d42bf8215011e103c20a844911d2198c2ad837901622a7210ac0f50732064c0cd800d0dfe1c143a084c10c8e0a0c00d82510b2601c405f88890aa2155486b91790566235c36791b50eee1f24331867f0d4e10745848c99079200ac10a8972883b1bfc26083990e0a066c0068647050603d40c98741003609442aa917900e20acc3bb88890b2646d433185510d9e1f2433f90d70d4e326401587a50e121f3448c42b381ea0acc09791528793042466d42b3801a191c26086ff01ea0e640c9819b0e820a0c00d82510aa2164c0cb86db0cfe3b848a94251911215d42f282510dae1b648a982b284a322241c2838315a6094420e42839e82385a038c00d1092107c26086470f7a0e643a0888903360f240e18071050625e4569841d858a0aca141c00d0c8e212420f888904ba0a0a038c00d07321d040cd83c903c621242a786470982118c0cb857f0e5214ac0388a1d12f20a0c27685948793191c14342b3898214bc31591b4849b071c2d285ab0c3e20fa054c0f500561db2006c00d0e0a03d43cc80a9123e2daa006c3990326066c00680f508e5035e135881b0041003637f839901ea15d4260841d01ce003406b824d0f3211841e28f4d04150936295800b1b42223c819400d87320394260841d211a1c1407a8575085a00341e4881b10a2010c15985f10c2a135468c86830cf60c3466385c5049a322a1e4c41d0aea130477384610ea60f243948fe4885b10742ba84c10f323da41ef893287330e6407a84c10aea1c14216843f1dcd10b6382842d1aa6140c0d88f90885b024438284c1090210742ba91a11cca197c00881b10f3210b40104481898214bc69983df11d210545f88932887f197c0d8899a885b35a40fa43d5883a15d442743d185b60d4a1ccc6ff07a2255c1ea839907a21bfc382895487ab1bfc1ea870513750e6637f83d112ae0e644dd8adb07ab195427d8f1687a303d438281b1097600ac3b4835e80cb019401143cd85ee1eaa1d2c2eb05ca053c09c903286f3454c46b42b986fa1cca0c6ca61157a09bc54c4149924a12744d74143937212744d9410596ba) (ReplayFast.packedGroup 6 0x150427f845f08c2103c20687a304f509a63d4807284cf32441318cae84970bb45a54171849628c4134817104c6327c16f8ca682e3092c0b88b7e814f029c380820c814f197c053417184962bd416f8b74814f029c0b88b8b16ce0a345b541718c3e05c4053834d0baa17242e8826180e6321483886b9075a0d245bb424d816a144409c82e5044505c6053807302e2187c380864d0baa0aca116c073071a1ea20b8c171183e0e8c1468bfc841b01cc05784ac831701cc0f6835b03d105c630c80a700e6099c2ea87010c9904de37e84a081d7168404c85a311be05f2053c073014e463c08e842f0cbe03ac4fe8231173103ae039918f014e047441e8037110e03ac1d786690e0217f43ca80c9023e211441c8075071e0e346fe8cd3215209342838517010e3ef481a9099081903ae63083a90b1201d2053c0a70e0229d430c80730082211c5408804814f01cc41e80a70e021e542fe8137231e03ac3448074826f187c13c8527007e174405a40eb80e61c048c780a7108a21fc39180750cda06ac4b183af02561d641c6819f016a20ec09b40a7949e01cc63083ad179901d60398021014e1bb40b880750f2a10a4098817100ea00843368013014e1bb403987950896423422d8f8d0cd22f44382872310fe062c39681b301d508061168afa81d701cc431881902ce07fc34f822501d507fe1ad82430d4614b46e740eb81d60dac34f84110e8a221424a88828317004c3ca85a70b4a1c8c43f86db10ae36c20b8c021014e174437680730e46004c43f86ab0d4e0ae433d867d08ba36c405b882f14c60ea41bf885680eb01cc01080a70dda1c8c009887f00ea04dc0b880b7004201cc43f8723014e1bb438280750ba21a1c316864d1afa15740c590a51269062e01080a70dda1c14039887f0e4601d42e8864d1afa1574343862d214a0d6414f417180e6463c34e807310de18fa09bc5d1206a3e046d885fc80eb01cc010866d17a219a438280a70e46004c43f85470ab204dc417818b08b601d40d9817080eb174431b80b11ba21a74182863f108201d20c5c013231e01ca09bc073004219b45e88669014e174432f86ed002621fc09b864d215e12b40c5849b09220b6c04985590aae151c03980c91072200c1ac80370096140c4c5848304021ebc4bd418b8042029c37680730ba2193485782db0026024c3348705019220e4422803702fa262c39682010f5e0daa09bc021014e1bb405b41258026390c13040a780e604dc1d68171026e0eb41d480210026029c039918f08ba218c33487010e0a0d6c1aa869f044a04941b5837f02160bcc84d41378042029c0098073231e18dc22e87010e0a1c8c43f8137061e0c1c417880d06ea06cc1d7413785aa088a05ac30f05d6088a053c0a70026008405a845d05a102d603980210cd241cc38082e9014e0c3c1aa82d7202a0eb41d4830d0e0a004c3ca85fd1072211416c820120561d8484d83db097e12841068bc0814f0ba438280730e46004c43f8021007e029c1d583a9060e197c3808669016a1e542fe8847026e41bc1938359048608244644137871642a422040b5816a18dc09b837506e636c2053c013007e0ba405383af05e60dfc1d783551e0a1c1401080730cbe19b43808669024a41cc05b8013108e062c8338760814f004c01f82e905ae1c14039872310fe0084090811d075a044c5e880a70a22197c38086690a92262c1778795107203240ff80930f5e0c6c14e88c8863701cc81586bb1192230c208849b11550bbe38080b6826f203409b42e985ae088a168c01321360986009807309420f6c56789e904c20b4216bc01300e60b6c16a83ad02e10b5616d82e51b5a0baa0cec7d9102e2cec398819c8503338c1408cc88593294451584dd14ad0196286850909ae019215fc5d5008a07a2126c073049a088c83785ab0bfa225401042b98bfa3ef212ac61f0baa1932065c7d90fbe032c12a40d78c3e035a159c6c100e50a9e22a918e850f214c2cf8d0c850b1d4c0048f5e844700ac471870106a60d641114283800e463a140c6b919b9061609784d10a5a3e9435086b3030a18ac3a64273878a388c5a484e90d32107c293425782c60e4474483850706014c16486c281c71674071425180320cda126c2db0501085683e802083fb00a445a41f591360db20f7c5690669073e42a8072832b00742c641818d060ae20a6c113235903fe0e288d681db095c03940e58082254206bc82100e5029e053801c8163072433e85268153010413d845b0191023e2b988428117026c393408189ae162a02fd1211ec23db4019c273050d004e7f2827c801f15cc39b8b47219e35dc139808a801b197c334863f1e9e145c19d40078e0a00ac00386ff001a21c448c91c7150d003637f84c2800f130437f83990e0a001c6b48f910976141c0158919122a0034323800f1202299c68b8391019a0d7c7688033067e0d0438f400f9ad23cbc48a400d8982001c6b486ff0e0a00ac48a89190d8e00344808a7f0eba1f6a006c0070dfe0e64382802b123212ec7c885070a0613fc07a85750afe05dc53380cd08320d7c072899b126607bc4914007811e003c02f800d000e0e6438280f50982275413a88a30106004c04082db1e9202c406b8101187e2f5c17782e905c632d465080a91939035e16d8c4f17c20bbc17482e319e633340548cc28163))) (q (q (ReplayFast.packedGroup 6 0x38c0238073014e02041788669050104e616c8019101d04de2bc91d4824b038c162826881c7029c023807301021eec8cc87ab0fd604dc05ac28500e502063bf867d05f21bb487887eb04fd011e03980470102004c019826d13a2187c37680a70ba202c44bf81810af21eb2040c0470cfa01cc05a80e30dda04941d78467149e01d41c68cd3065a0202092c6ed05ea40da071c4e1016b0eac05a80a7189601ca05ac0470cfa072403980b50042283c0c68095024a0df41bd8821083e038a092c0b504b20082071c59d0ab6038c2bc86a6816b011c03986ed08ba116c22a80b51b9221fc39181251b62149485941259b9201d40d58073075a2a7c0498193111a19a40d781ab00e607e40ae820111461be205ac073016a0d1c0bb8074816b116c22e80470ba21bb41d683ab00e641fc05886690e0a25fc7c681cd02de0bec05a8dd109d601d454f90730a0e06ac35f81ff040213e205dca4f056902d66e4837d1b61011e05a80a700e6011c268857901760eac0928583035604e4009845b213600fc4178e1d0f3215647884139817604941d580b5014e011c2bc8073068e04e470e850706f1049602380b500ea049409cc073068e029c2bc84d108b6111c4e8855b06fa09a2092c07500e60dcc02380b5014e15e470e850100e601d430f84d10f5902ee05a80a7008e15e42688073017601d430f81391c3a049428083af06ea0dc434188148273116c36041258af213c409c82f31b561b0205dc0a70af201cc05d822d033902ee2c180a70af213440e480730026112c22d8455213638746d6850711720bcc71b8cc1075e169c2d5868318ce0c0c0cf80bb0256196c76a8b98808f1c1405a804704c204941d782d5149e01d4169838b058e390c1874125816a029c130845b0896117402384a100e6049403a8dc906fa0d1c52680810ab6390c1644125875202d405382610896117402380731de204941a38dc906fa068a130c2b3008f1c1405a80a7075a0db452782eb061e1ee4023912504c10bae0a782eb0717042c4764379900206a21b6c3ad00e601d400981ab05aa2064721836c85a70e341c782d286eb0ebc1b880ed05a50dce1be87de868f15642a685530a8e0dec40a40b580e60e74010834706f60df4019809500e6063450780b5007e1d643dc85790f610db6187822286d7232c338435f80761eea1acca910866329466b43558a12135428e434d9b1e1aea1a5c3e70b4107c6028871303e109ce25e82728693190c05342738a5a09cc1e2860521f90d060b686e28677087477941998172066219cc4ed030e37bc896433785262eea19acc17183e2bbc60d8c010f2e2e72196c61b0db509f613e876700650c8665082e119390c6e01d8d3686270104449430d82a20c1411143078daa1f8a181c03f105e15e45a742dd90a202d2168c34b11990afe1838222853f00544ba4229812a0322107d06d1d41054616e90ee82672f7c5f08433169503fe03c80ff0e0a21d207fc0ff10ee1b1c00a831310c903fe07f8865005621c4381887506b230aa07fc02b002a21c4381887480f300ac438402f805e27dc4ff843113f1019625089a68007000c0328079026603fc3a5823b047a36a441440ff800601242688f610a9e135c2a088af153209d4545828b143203fc7ce41338006012403284d11ec2153c2a087eb1b06376c11d829e80f3000c024806509a2135c17e815080cb000c02484d11ec201e42988003026601e43a5806504ea2a2c0e185db153239547ce4133800601e43a5806509a23d840e184d70d9e02f40398da91822015c09988ea80cb000c03c874b00c901e615f8003009213447b081c30a9e135c2a0822905a2083c3078247080a01e4232809500450b4611482bf000613447b081c305a2183c12342d18a9e135c2a0840500f21b3c2324229857e000c2688f610a9e15041ed88af00061424285820f0452234423442bf89a2000c7b0850909fe08cc1188e6280cb1344032429f9b5222ba14ec2bd0f5108a6001874b041e1824234420f89a22a2c03883db053d04ce00381ba81cb06c426481b480cb3d842a78541115d000e54c813300060bf455280650452089c1078ab914f617b480b89d680cb0a74099806503ae01cc001830309a200ac072429d8aa204cc0018065060615040c786f281cb25cc562406580ca000c07282bf04f70a744f840e58a1613fc00180e50a1210342098065053e2a2c02284d7216208c400b82d1053a09ec234429d8e322a62072c003008a173c30781e880cb000c022829d0386142427f80e500e23e0c04a8321022a047c032841305d308cc3d040e58006142427f80e5197e104a072c0030c1e0afa001ca9900060394545831b0386304417440e581ca04ca13dc6610bf1000e099800301cb0cb4414400382660cd427f8509081e104c00181c313e209ec0388d3501ca201213dc00313e217640e1827b06190cd654c831b10120cd4190812114950c860e184d70a1213fc207840d0f460c8219ac1c309a2142427f8873066a103c55b8c110202286219ac4d110e60cb41518a8b0266070c28484ff04f6078c145830d14323044209432d853a2a02190c0770b650c6e414813389aa134409985d90d5904ce09984d110121e92186c6650c0a2922174c28b14310b5e14f8a8a85a327bc4f5828f13c50a7e4f8826315310a7625e854f0a12) (ReplayFast.packedGroup 6 0x13c0008c531962081407a818119de0356149866719f100c600082c900650006658803104d600041338cf501aa08bc63b828f05222eec3ce8cf881ab04645948001006209ac658827f0bf6091c0cc8bbb024e132c6bb80d5056506663ce876f0f0a0aa43388def0972427208cc001006209ac6588231047e31dc1478bbb0f3a0464338400199620004594823118ee02b61478bbb022e3072000c1db033232c4102827f01ea02b4157874f0e2e000414040ad80622e2401281db033201cc658820504fe03d40568cd1047a08bc67a8c7704aa0a3c0fe81f1177633a41888d7719be29bc32440ad83ae0d3c1114031996202b40eb82750062088c649828b069e3342145c22f058d02b60568959165102b6056828b19d102b6150826704fe35dc26580ac8517099c67a8cb1051604545dd866705390a2e13382a1015b32c4338874919260a2c0568bba85430a84658426784ce32c2169cc77037b198c1488cf8806309fc0188a81192632c40de8233058f0a2463b41bd996203d410282af0e9e1c5c01880b303b6010413f8cf5037a2ca4000c00104ab0fb41fb83d719d106f630b8c1c806332c40d2820504fe03d46298021006602540de8cf50b7a0b1c7798035004e00c46748b2917c6047c03f86510222185c8d28a091ad20952163c1bd19ea00840198095196209fc44380c9015a2ca40218bbb0e920ace674829d8f2e33e20deccb1015a0a745dd40ad9962081413f80f505660abc3a78743015a314c01981bd211e33a4594847f19ea183c8ce40ad856632c407a8205055e1d3c38b82c7039e09fc54080ad022e046c5948cef04ce33d41fc8000815b32c407a8205055e1d3c3db819904fe19240568ce905a619bc333811919ea33e459483f70f010b4e5c48cef025a10cc11f89ad07e233d2163c2c904d50ace13f82b304d600840208846856732c43ce8cf904c21e740e7876f0f0a1d941548def04aa1bfc2668d69215619c467d823704663ac44c842a98226046c154803284ff131413f87d1056632c401081c90cc60b1c164c11318390b1e19b8cf8858300ac4b842b384fe00ca14ec663052633e2142c95900650a061338cf484ff036c003825484d308441158c7722d633d2133c663046633e4130c29118ed09564d581cf80520eac66f4125824a33ea0d5c00704a902de33681cf08c101d6015896c803b01d43bf801d0026187c376866d0ba2193413689d109ce13943b587ac80eb1dfc00e80130c3e41b4410401d8dda1dfc527887f0e46098400e85d10c9a001c7c682fb03561c1c85980b700e906ae37685d104c2193422e877f105e06ac00386ed0e0d098637685d10b56186c31b87a709ca1a9a00eca4f0cd21dfc133801d10de0c040d5826084cf1bb42e8864d08ba1dfc527872310fe149c33d882f04ce06ae03a81ab0051099e37685d103fe1932130c1c51e2608242674259944228ea116c50b06a90806321818f0082032404983491442463c4fe81c30c7a000c3078fed00fe132c82a8b050ff20f842c341cd839a00820ffc0070e0d0736019918f012a1cc474a80070e0e073401941f985ca0afa0fbc2cb15a90736547809507620b720e4c7490ce106be0e384830a920f9c00b41a38c8a299a0cec5ef21a5062e0da80db0375060601389dc82fb14147ba40c588a2010c0624179805624620aecb0b0a4d055e00c87d901961cc40bc855a81af01cc06b86d28277132c20781270092005a06ac79d01a904e609c8b2f19fa0fdc680413982722cb41fc8cfe82730fcc2994137847608e2092ccb504e22e3207cc02104d621743d085d901db055c74184090e1902ee1338b86816f0e341bf40298e0202ec03980ed0052025440d80b7150102ee0768029017601ca014c0ed00e61b34053845b08aa10a46008bcb17d62ff460b89fd00522bbc11886c88053306440f86c907e600a41028233183616ec2f084a3183e11ac6af40ed80e62d440398a4b149a03b407186c10baa029c31681cf024a04dc382866d027215e406b84a1013603e4085848b114104e61bb8461075e01240c5413780e61bc442f412580e61ea407140ed80e6038c17780a681c730741cd8c0081033d8425d8728801b19a40068073008e029c04083cd08ba426c22d8c6101c60eac14040e392621282006c701001a0eac0398047024a029c22b80e305e2020433480ed09aa0b143418137149a205209bc3ab026d03b60398047014e020407182f105ee0494024874b001a19a432f80ed02720eac02382f1026d04e61b88138826f01cc5418da5183503b60538637089e111c22b81c900e60b04076832706520cac31f89f305ae091c2fc83ff0a06389c7b4400d80e6011c092874b01c60bc405381c9026e0b040064137808e038c17883af00e604940538457085219a4382865f0c6e04dc09d880d1c0e09a44f9834d02ea04c40d9413b808e038c09286690e0a197c09b8073014e0bdc1788081027602dc053413b814e18dc22b83af00e6111c46e817b00e606046338e270e52000c3f281b2826f029c31b82f1075e01cc3a58049039204dc16282c30c7e008c1f481f70bf2091c28c865100a63c940d94137814e01cc406880f1c0e27cc6c7813b02fa064c4024125808e029c071813705ee01cc04084a10dfa049414e8072824b011c07182f700e6029c040813709421bf4092813906e2)) (q (ReplayFast.packedGroup 6 0x1c1358fe50bbe19340978d77105642ac541802b001a050c3468148808b0034511403f8386071c03a402999aa336421c8a90801b02b4014800c803b10e41388caa801b029c057801d001a2a04014c701085204c401f400d801a01cc01483b101f100a6006801d007e00a40898121008a19c4119886a808b01cc00e80bf015a0dfc38081830762198c076400d817e003402e401d815a00a401f801d00660484039818d0042011404a80bf02de01cc1d880471ce625e4182875908be42640ab8e42803b01cc1d88047061a00740fc4045815a02fc1118029007e01cc1d880471ce625e406a82e502a200cc0a784e71d7e1df201fc073008a0ec4023830d03f20074019803f07110176056837e808b02fc039805d0e0202b402285d9030607a400480b502ee1f0a05ac705036600a2022c05d0e0a02d405683b1017e070c039804501ae151473980c1016d035e382805d016a02b405f802900e61d2c06b81f51c3a0dfc81881b30a0e236c0d440b580e622c405a40d787621c1402e8073008a07a42ea859f0b3a1c0406b80b704d6083c41040d78b9e1754039899701d901160208045016e0c2202ec0ad017e01cc02e899706fe035c2cc87350082077c0e180c10ac201cc1bf800d0762181c07640d780ba010403987eb1fa6209c4cb881b231e3a0c2df87c70e3a128202ec705015e197c02e8ce0815f0404014405d817e02dc1bf80b500e601742ac88db06b60ebc5db8293116d017605a835b075e02dc05f81dd0e02070c039900707062b4c0b4817b0b42035c07e824700ba046425680af141a042a08ccfbf036503f603980bf016e0e0c0bd837f0ea639cc4bc866f08ca03f2085c7ff126903f6380820d1701035e32881b2816f1c0405b80d7016a231c05f800d04d60df41bd807304f609ac3ec855b0af212b431781ce81af01cc0568029126a00540d98131015e2e0205bc00d016e02d417c8118816f042c49a40b58e0202dc06b84a100e61fac357843b0dfa02d436940d780e61c0411180b709421fac06b8073039e0ec435580fc81af1eac3dd85350012377c355807301ae05c205bc3b7016e073c0c0807307622b6439a82870446049417681b904e22f5a0c0c0b700e60ec456c81cf0302088c07e82df0efe2f5c1388b4a816f1c0403987eb017e029c3d5857909e2060c05680b706fd06f613880008373092c092419f80020ac45c241998d72046e5c38271195d02fe03980bf023602b423b411b80e6204c08d418196e609c464e411b805202fc0568100823301cc4168124820301cc0e788b704e22e0207ecad9024a0c84170827116e502fe03980bf05b60ec400680d51fa603f206ac151003a0b9205fc349017e197c06a80fd80e61ea405688dd00e503560208dc9014e10a403981310f32201205fc00d076201cc15f801d061902b61d5802880eb190c547807480f30fa428d80610bf101d6325802080db08b42ad40358b0e1c1a018c03105e22b640f184b2806300ac168829e8003073c018800100f100c60188cf90cce00d2031c041017e1e740104035996233bc0838b8902022eec0848b29183a1ecc66f4031996209840318b29196200c407e8bbb183a00040568cde8063073c018800100da32c401a80750466098203accb100ea337c60e80630002091c19b80ad8dbe26c41354075996200d403a822f04c101d60188001039e01b6015888080c732c4031828d1925018e036806318ed01b601a80010a25018e14d8cdf0fea2eea018c031040a018c59482691961018e01a8001040a00ec8564035806a32c202bc09b033e0ddc19940518fb23dca026c0430f3100d6019803104c2337c36f8c1c80632eec1498cb0804f1e8413a40258d1a15a43c94001804e00d40128001086a06e2013c03119d2009c594866f19ea199c6588cf90f2e2eec08d8c1c806b00c467480271652009402e8bbb006a19bc67a8667053a32c201ac027004a01740938cb119de2eec031803116520004026807300a2198c67c87cf08de00d41604051965233a467783f319ea10441158074809b009c012805d024e09fc41c403180a20094000803100ae06e2018c02700a232c4018802504fe03d4026805d00c601845dd80d5165233d4658822b157e33bc0368c53004207240c0406d9aee3d840be8a7280af1f5c0184051804a000421a8cb10cc633e4012805d066d00d6113821d19a2314c41b82750532324a018c027004a000401a803119ea45ac093403584fe132c6bb8032806317ec012800100622eec8518670806338f4013c02702463072013c027004a015c0008aea804f009402b80010f21009663b8025165202b46584025804a0844658402584fe009401883ed004e33a46bb803519ea0fe467787d7006500d613f8d77233a00ca013c0f503fa0fcc67a866f19dd0096013802518a62e245408c93051232c2018c051000203d4036871b0ec600c467a81fd0c06178c0f88ce918a616e40248d8319f60bfc3b89142806306f4658400184fe03d41028cb10002314c019803119ea1834307866f1eb633bc67485c7006a046459483f3183a044c5dd804f1a4e074c38a8773078213640cc823705a5066616d8cd114aa3ed42b5411980020a12018c001006625642fd8031177600040198021012a32c413f8b29023207243a484cb19f21e5c6748f5b0b3a208208cc0311776) (ReplayFast.packedGroup 6 0x19a400d4089838a070c08c406b801a0e1c1c282cb072d006e00384b50036396c06080d500d501e600690e1001607ac61e82f11df20a92035c741003604640d585430afe153c04480130aaa1d9c2128007096a396c083882100561bfc32f80c10c5a01ac1f284890bea050c5098249067e01e429591210f4a06141de814480f312d41f284890b2e03ac5698078828712d41f284890aaa153c0a182bd002225e4096859301d504663d78245016901e625a83e5091215fc28d8079032e059a075c00d07ca066c1cb86b50d420cbc2fc406b8356150c2bf854f0112004c2aa8767084a001c25a801b1cb6041c41080f10cbe19d4162897901d6165c0d9812700d6448408c8184836700340d940eb896a140c2c9848901d6091479c8f66823300342a184b50afe165c08c81b3833606cc359839682330034009802b1cb6030425a8007024e122407f801107ce3a243d2811904060ef41e7824512dd06ce006854f08fa06cc0cd851b016a0e5c1978244835712d400d8e5b0182001c06a81aa83730b1446941ab8cbe12d424384830a12145c281908d003615fc2c281b3016a091412483bf06ae0d4a0c2c02b1cb6030425a8185035506ce1028d890f5d06ae5b08b3515c22c5c5998aff0c0217fc0df41858056396c06084b5185206140d586010bfe0fe465c8b8f18b2040c77941ab801a12d472d80c1005630a40c28b9118b632ec6838103043a0a4407f80b518fa12dc12489df027106161f983f7197a2e4c62e81030b8e0cea083c0c10c3e035400940eb844a02d2044c4b50036396c060878b115100960128677059a0d8a012c6ab060202c409e401b896a001c01280370cbe011c044908f12ce006c2a44089896a0a0c023c111023a299201cc0c90a06271a012c047007209dc01d865f0c82009425a8007011226340418f4b07ce1222044c0070ae614ac044831f0615022600680f1096a35a40d88a8500761914295857301fe3a6c0c28053073e3d740eb89651af22ddc0838ca0810b075c3a0403d801a00ec5328053010a075c4c886ab020900e632f80470c82063c01280ff096a001c01580391ad229944c680530e8203043ad862d1e461e940e0833f1552051201cc013005603c432f80470c8218e40c7802501fe18b425a80070b2616440758039007a351c3a687410182070419f8089046a1e9408c8145077a0dba0a2c00d03de26e208cc00d0182127448840eb896a03ac029814520ca358400b85b50aaa2b4c3a040eb896a3a6c244807b87ce020a023c4b5008e197c37f85930b2203c403d81b31fc901ee07884b5000e15fc2ea803b06be04dc0d5864d05ae18740978f311afa121c18f83e703260ae40754047896a197c53280470baa20040094047896a197c01280ff0dfe001c6b482b9020a193430f8013017604dc02386b91999009600684b5000e12dc32f86ff004a175403d864d047204dc0d5861d025e424c243882b022e0ae454180050056209203dc0250baa197c015800d00761bfc25a857f00f6001408b859321f2122428a850912c2075c0dd407b896e12d4003858506a6075c05a807b1ad2069c08b8e9a80f7003456d894d0ada263442183a7104a44740604025801a03c437f865f096e18b425a8007002600ac30f81b30c8201ec08b8d69000a1cac4c68843074e0304290802480f70034009802b01e21bfc25a8119063a121c2c985910a4e368c0dc807b1a8e02d450887a504120cfc0f78918837312d424385570aaa122428a85170a920b3c09e813f037206ee1118e6f01ad06e6006881d0f4a34ec48c41b38c3e20844008009003215220d4c00704ee06a43264133801a04cc48841a98afe063c2bb885e81971e9400689190d1a15a402ec6c714863c9a01ac00d006a190c0ff4035801a00d42ac800700ba233c01984bd0fd6176c02483d911aa1c1a02ec0350a9a154c2a3800703160084065800d00b905de3a48020819705dc065418b801a1d2c3f5803508a2010c2ac8557000e06a40d987d503161b320d9c00d000e19c438386d111aa1d7a0d4c093124501760da82b4806b003400388c5001a00d400381a90306288402e844d0886156c135800d11661c1a02ec00d035200d400381b301b606d402e41b3801a00d400381b3036e038a0d9c007020106a601a80328303071486885af148900d601a845908b613d40c081a90e6200820d4c00d08b600d422c84f50302001c06d87070daa0c1c0ccc39508ed00d60cc899703321d2c2ed81c30302001c0d4800d0c0e00d20d4c00d03321d2c3f5818108b6001c38386d50dd203b41ab839308ed066622d80430711060622d8181031a060e26880030e510606006844908b228842ad40d7801a2462051c00d01ad008e01185a10b66093c0514171915205be20880c082d316bc1cb415183ae02d20a4c127213a004a0a1c1770722383a098c00d000904667f38032821719b44544101801a1a1207ec00103322b6207cccb7190617b42e7852681af00543c440d59aee22a2060c02b001a243a05fd0030b4102de00681ba816b00ac00688be815f0fdc5c340ad806e00ec01940a7801a1c1a03ad07b080604b202ec03300ba09aa00ec02b001a0074138866f195e00cc2658d77195626b41fb8b130246038a00ec033085210dc00e9029033d01ce006801509dd017609687a306d5011e24680ff0dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x3e00380050ae63d842a184b507be14bc8d186630819002600380050ae63d842a180091ea2423c2574009800e12d400285430aee0304004908f090e193c00784b7023a04c40ea81c90a6e023a007c4b5000a150c00380410012423c03d8484801303040028007008215dc2ae8585001212dc0078847022604c40ea81c9011e0ef43468f9306a618040a8400f801212d400285910255002600380410186024425a800501fe16443aa4005800e002402a800f000a006c25a867100aa002400d808301ce09ac0038009011a196432b80310afe13b403c87408107006c04140558062002400284b50386006c003857f01c23cdc37f864f0cae1964046803d022e044c72d826b005613b403c80eb03b6076402a40798386078c0f080558b42175a01ec4b71ad22acc09880c103aa072429b884280731e3479340318012001c01880dd00f20024002801b096a002a018c009000a006c25a80070626002e338879d04d50026018800b0506002c07f8031000a006c25a86710012070c2bf826b01ee09ec41987d906ee00ec28b83e70a7e0042005c00b0062001400d84b50ce2195c00481c3000e00e41358127025200ac41087d900fe164c0bd85b51aee043c0ef80f880731e1c01c8e5b007900e608e80390b2d00f66bb88a90181002e0188005003612d43388009000e15fc3a58055096e1e1c05887d5007a01c4060800b0aaa12142818597023a22a2058c657003612d41358127106620841ef886880ab00c4002801b096a19c432b80ff00aa09ac07b883310420f7c8b24055850600c6002801b096a19c4004800700aa12dc74480ff010a02d405881eb142e03ec10b803d11f50036006803083f3003412c41f5801a0d020bcc00d02f107c600685f281cb003407241eb801a1c7a0f2c00d0741077600685a883ab003417341d3801a2bda0e7c00d1375062600681888393003456d41c1801a253a0dfc00d1f8906e600689de836f003438441b5801a1caa0d9c00d0e5d06c60068768835f00341d341ab801a20920d3c00d0a7100b6006802c833300344c84197801a28820cac00d036d0616006883482d300340da4159801a06c20abc00d06c1054e00689b4829f00344db4145801a244a0a1c00d1371050600689108277003448b4133801a23ca083c00d06cd0416006895281ab00344a440bf801a22b2058c00d06c901ae006839680ab001400d84b50ce2195c00481c3017e076c0ec8055090a0d2c2da4055801a03540048005003612d43388659038602fc0a984d503b615840ec81d70cae1bfc003857f0aae109423d806b00561f5405886ab13222c2c1cb838302c20b3c34080550a36164c45d810501fd0156006805500c2147a058c00d03861dd433c80b11aae05a44bc40d5801a02fc0028e5b00fe06c455940bf801a001400d84b50ce2196432b80090386001c05f83df0a5e3d442068f610bb6360c293817f058a0e5c4bc40bf800a006c25a8671001202fc00686ff0056035432c8657038612d42bf80eb237a078c88385610a4e153c2ab82c500d625e43ea8397025205642c987e681ab003425a87870cb2195c0e181270faa03ac0f185610a4e252c0dc8557220d02fe0608005017e035430080b481ab03fc0608069016902fe00d8007007645940618083802209aa034c0690685002e00681c303d207942ce87ad1296155c05f4009800a12d400d80070afe19c437f86570cb2002c135885b04ba368c3cf850907ce0f7c004809f0ab642cc86b877501aa12d425b80ff010603da06ac0071aee006c135802b096a0044093808703ae03e2005c00d0036001c4e0800b231e12dc0cc400b801a0014003800b007a03046bb80b50c02035447d84b7023a0e5461140d5896a22a201ec0411cb62acc696811d0185002e002800703f6002c2978e5b131a01fc6968e708017001400d84b50ce2270432c8007018235dc454901710d5001625a80070016001401e842501aa03fc083823f03aa03da083c5cf0c22219c2f5848881ab0034002803d0846155c2aa8007001635dc06085cf096a070c25b831d0c2208fc0938a810a4e01ac1ca8779055900f625a8140800b198c006800b096a001407f80d5020e00ac04d81330dfe35a42cb85031e6220848a680110e8237bc0eb803d0e3e0d941e54133820e001400584b50afe00443a0819301ce066c09985550fb2368c0f08ad3062d04ce2e7908d09061844284841903ad041e06a801b04d503560028007001f01048244005801a002c2fd84b5000e12dc37f800f022635a400282e70056209442183a70ade3e4a03cc0410191003e006801b096a1bfc07084b70386002c06a80071aee173c2bf826b005601e48a8812d0b2603ac303823d01f241043ba800f002e065433c90af0162168c12889d3229903e60068223096a001c2e0814f026503ae0068223000e069c1a881790f4a170477a4079801a037407081c301aa173c0758ee30c2232dc425908d229a07842aa8557002e01e4161869b13a503ae44881dd04f61f640ab81ae8017173c25a81c30036001c09786050c56183c1ef852f1566198c24184890aae1094075826b0fb2368c07c811701c204ec257800b00f20b3c6c685631b0503e633184b507be120c00d8007025e070c3158ab309121094075826b1b4600443a082c5018d03ae02081130185035611980f88037) (ReplayFast.packedGroup 6 0x2408e859100561fdc01e862d0c3e19a400f859b07c217dc0d49193004a090c19f80171ade3e345144017800a005a012c0c1016a3554300802e803f00242c8811d0dfe004428180050fee00f4334862d0056016428485150a2e15fc53483eb00fe02d45228a4104120cfc0838d6f002f1e9406581ef0089002626680110a06165c2a385451ad21bfc28b8067000a00246fe88d9019a011c02c85090a2a145c28181c7080201fc03e83e1016a005c56686710c3e1d4c52086750c8200941a24011838e001c00f88870222047400880770b6628240044011899a007c08e8011149e19c40888037012a071c00481a3141209743288cb6801304c40028008803f13340338007003e35a401486690eb604a40668039008f03043d28005000e00ac0a283fb028100e6297840c8053004400f84cd1ad21bfc0028007084e15fc0948033015a19c4029809b00ea08fc8a880170bf603cc26b81731de221840f28057027e15142ae802904ae00ac3d286e10d1a06dc0e78d0b028500a6266800703d600ac01487a51dea050a004c0090056070200fc011000e1bfc2c98591007a187c33480390b5a007a01ec1ad0056045c2668005000e00cc338823f22a217ec83d91d700361e940178567007a01a47c980c1087210c403b8b6f086a21f201ec1ab0d1a017201cc1ad0dfe00ac2c88593000a001c2bf862d0cd2190400f803d00ee00e43438dbf008e02fc02a805d8fba073a02ac1b3175e3c9a023c4d104ee071c0e080450d8e1a3c1118581049e09f40fa8d21065a19fc0aa854a807300e4023403d8dfe06b400280070eea1a1c01e8047808e073c3ee81c8808f06cc02e403d800a001c01cc0450366429200fc62d00560014003801b0f4a1d6c0658567003e011436380c10d1a094a017c00500561e94065802f0d1a0112017c007000a006c3d280cb0a46159c4c9804480530d64014401b80560502008c01b035a004431284cd000a001c213857f0cb6169c01e825d013e197c37f8591007200cc399802f0ab500f600286250cb6166c436801b035a00442668007084e15fc32f85930b2200cc0568039005e146c3f3803d06ee0064127816704be07b201ec57f0036164426680110cbe00cc32781ad007200bc0028007084e071c056862510da164c3f385a10ab61b1428d85af00561bd43f78145017e04cc39d8190805f060c0174039800a001c015815300631f740ea401b8022189432784cd038e0014003857f0cbe0024056886d0252037c00b8589013613b426b835d0b1e125a008c64f038e025401b8111023a34940d18009899a35a437f81311086072436380e91e4d001600384b500360014004801101fe00ac0198111008e047432786ff006212142a1803c806335a425b83df018206d409881d5108606ac01c91288023004406080f50012001400d84b5000e00cc29783df22ba127a008c009000a006c00383ed01ea4614019400980f20304018802b000e1e9437f80090bf601ec06b400980aa12d400480610a06196442d86ff0a0e193c00280070232163c2c9803d00220ce4533407b952a1a34034406180aa01841f385090a2a145c03c80c10c9e00c401580050afe1bfc33181190a5240845228f390492066419f902702f1018600d80050066015425a80091066020c05c84b700f6196442d86ff049e195c01881c70afe198c08c8061010a1aac2ee815c810b198c79c82bd0632153c4bc833103010186035818704061214030854f12f2067428d40838036001401980550cb2001c3a089c90cc604641018f390f2101ee03c8031000e017a03cc031000a006c25a800707be14bc2578ac9008600ca02ac0310012071c00284b5000e01543a0801100f61bfc03c80c1025e0f7c29784af1bd63a6c559860b0c5645347ee8a5f03ee031a03cc6ff006212d4015801b00f101ee018802b003612d42a185772346030403cc0d70a521e94794847480d33e4c1de814080ab01542c880550a86468c2bb855d096e00c4015801b000e04c404781af03562f247c9405580363cdc2fd84b7006200ac00386ff00aa2acc09881b50f4a06bc0d58a951f25015600d86ff096a002400280550fb200cc05c8f370aae00c401581c702261e9424485490a2e01a46b1813d027e34ec06b4069849a0cfc76880d680ab120c24385030b2e044c0194031800a006c25a80071ad214ac01884af1bd6198c74d80330226412a018c005003600cc25a85730dfe14ac6b480090056071c0039013168e053401886630a92051c0dd4031818212d42b980070a52002404a8b471a1214ac80986ff09a200ac0e38005003615fc33881190c9e3494018837720060c642c082490446052c19f86c51cbe1a3c06b4031812a349400384b51ad22d1c68484b7029a0c742958573202603242aa847b006228a402a869d0d4a12ca02ac52b0ae6404c6d5814b026a01ac1988d56806311ec2aa80951a4a001c5a38d09096e14ac2b99013038e00141eb8ef70b3e003c111814b03720e92007c52b09a215fc31a80611aae3e241918eb08013001400d8020800b00c40048005096a164409680050b2200c400780c1001212d42a1908d003603fc3a080e303ae078c05a86110c0201a2018c009000a151c2a1801b096a00c424285170b2206841358129002100c600484b50036014c018823f00160212018c03b010e)) (q (ReplayFast.packedGroup 6 0x5c4cb879910d5013600b80ff05460084006804d0e9232cc0238017018a30fc04a88e7141e0634000918f088a2144229808b17ae2eb4027805500720ed43fe806f0b6d01563378046809b00340238017004203146558c3f012a239c00082070092030401c83f707ea0fbc42880b517ae09040e68057009a015434585ab0ce619f439f825b193a1d441b482ba80af1cdc05b82b480ab318c2e5833f152e1ab417a835700563274099831509f901362e58c3f05b60b8c7da8c9c809300340238017097a463a023c01701fe00344518047231e1e6403184a70b99011e006801701fe228c04880c1008e206c1dc4047802e011c07f800d11460244084881b11cd011e07f88a3001a0134156402d83e202fa00cc001195a0ee41328a81191d005e00c8035001a009c7f68016803300bc006802d003219c43078026803300340bb802d005e00340208003008e3d843a585db1f0a14b4102860f032e00643388daf045e1d2402481970192024c32d80a720aa188a024c1a50dfe15cc0648d0f01da18842b090b2808f05c47f687a0805f1314265802d801a005c0218d7700ad005e060800d004e000400b84c502e20ab4331826f005e000413780c100aa0fcc67883b904660a446394017818200340138001005a19bc33182ad04de099400b8047009201566758c4d04660a446384049801a0fcc54083b8808f09bc017cafd0466011c0898aee805b00340b881150242199c19a400d805a00bc00080610092003406080551f2a007433780af1705015600680c1009200bc0008061033e0ab41f98271170500360178033009201e40b885cf005a09ac09380510c1e230409681e703d209ac04d803310421e1452c85ab035a064c0cd810d001a236a028c79d00a1012601680490996012401780330e9600b4093860f001501260178033006a35da017c02f0026012403d8a5b00f603040178069017600e402a83f700b501ee0248079899600b2034c66b0091016e56f8263161901565c1826319190126334802d024e00bc00985d505ae27cc078817100921fac02a8d771ec205f42968daf00b601740348d910b46160404e81f880d300bc00985d500aa05c47b08d770a5a0b5c4f9802d024e05f402d8deb025a19340348d7d00eb15cc05340698132064c079405d8a8a186c2c385ac80ab00d40b8402f805e00b43368074805f00b4400866b024d00b607f805504d600bc07f81cb041612ac3ab802c805f01a4019826b000203fc01781cb041619bc016811b0eae12c403c402d80ba0004017820b0cde00b410c811a80f303046bb803907ee040c5c1406981fe0156336820a805f082c030866d0001006600c802d005e132c2628027048a35dc0908054805f00bc08c405581822bbc60d83f7182d00be016801900d2114425e80c1005e00e65898055195d00be034802d0032114425e80c1005e199c148803880d300b400c86671f0601a46318c79051a317a034c06905120a4464a402d803219b4333848d006601e407f81cb00ba01ec03e8c011b0e00b4654407d82060a445c5407b96260a44595407981ea13142658d77018200bc01c807905222c4a03cc291195e07f46554061962609c456f405d960e318c0818b62804b02dc07140198032009402e812d024e018403a81bf11b901d60938801001501860b88019004a01740308127025a03c405a82450bb601246bb8f61207614b46d781f300ea19c4135809b09da1c3c0b040758032063c053406999020a5c6594061806a1f4406d8169025901760b8805d006a02f202ec027048a2a044358027048a044c5408c0117ee0a245fe402582e203fc451820b0086024408c81c3004a35dc7b0903b0a5a454c068402582e2082c451809101520004214803504ea009402e8caf18c632b42528c8080bb04246398289191d00965898b0705122c3200cc171000e00646bb81188033001c0b8805d0232009400c8113150221aa00cc17100ba04640128591035a001c7b085db016a0224297841507c614246d786ff000a15fc093806104d603cc00c8099013a1aec2ad8d7d03ae1584859902c80c300144e1405d82e203fc451820b000e412a023cb0716560a6c5734027808e044c08e80b500ba0184013880680c301740208047023a048461e806902e21d2c6c180bd05fa01846bb406980ba011c0898027804e198c40240619ec236fc6c880a680bb02d4023811d00d224ec0898061040e1ff402e86630bda134c4e78001024227641928b21043a313c5d28a6118aa0ff426d8c4c80d3011c08980b5023a018410387fd00ba198c2f684d30002048454d8a99195a2c4c5d68cb309b632ac8ad83fd080e1e3a030c9fd0cd21ff202ec05d00c208845894061844e086c57e405d9636311c10e8ca0808f02d4600805d13fa19a4023405d980202d402e8aef023e01843388c1b042624e45fb406180ba2bbc05a8663183e0184013887922c101860888bfb1739017660080b500ce08ac1088c1b17ee17b43378d8902550166098884280af08a4010405587ee32aa029c87f0e461bac687404797d6087c60d4045999633341f88cce807b19a40854039965633ac1fb8cf6805f2c1c63883f718e900a65048724804b35a4040401f80262744136885e802f323464783f307e22c3464887a30cd20082008c157048d002600880590a12140c00280070dfe) (ReplayFast.packedGroup 5 0x3400581970baa00ec0f482310daa007401480f100021d4c04f8018803b00a40068001003900be37587bc803f02dc5a8400b8c860004005801e8053190c005d18f0007002c3348002803b1e8c00f4003803a00a40018001003e002a001c00b0baa00bc02386ff005e000c00580f1003a0004375864309960c6c20881270f763d840cb8043147e14b42ad809d01a100be005866d018200cc00586ed0baa00bc541800d026e00d435c8044806b002c01a9192805f002c37580f1003a000437f802f117900ce37f8001003a002c07886eb017600bc33688bc805f2f140cb81690ea605d400cc5d50c3e028432f806c801700dc01980190bb200bc01f84cb00160c6c093807f03d100fe37f803700661e8c00c8001005e1ba401f826b04f600740cb8041024e0144213855b0087064c0b44041899600be01b8033007e00740608d77009e00bc021804c803300dc00c826a805f0fc4017403f806e00d47ca4037803a00a608e800c803b0074366801d009200a454082b480531314014801d0092009c00087d90316117a014c6cd003b190c024801d006e032413c80530baa27f403f87a30082424c0cb8093012e20e4422842f007e000437586ed1a1e07e42868e430052202402c40538002014a01fc03f10790076024801d0f1619a43368170803b012400e804904022f32024c0e30002065c5a88a4b10bd011e03f8238803b02543a94019800222cc37940018de215ec2be80191ec200040238049003a030402683f1009f2e0c0de8caa809b32bc0de8b86803b000400c86f1008e003400e85430092038c08b848d00fe08e42cd859d15762c52024c6f10afa0064006801d1502047436640478032010e3d1800c803b1bc42be8577231e009200cc6f1004d000600c86f10afa010c05281a7003a0002021c6f1003202940cf40198afa010c00c918e808715ec2be86f100663d845c185770af6011c378819f099600ac2be80a3035e010c098404781fe1bc40cf86f10dde0494337803316d60aac05a800d047603f200cc6f10032221c00640198dce0062021c6f1005f067c091802e807335dc1eb8f990071010611d89fc807b00ac01640398b3a0852013c033004200e44738095004e223201cc0670019009e08e82b4802f04e40b7400d801a005c01c804308b61e2c2e983db09a214b441e80c90126025c013850f07c201743fc8a3b00e9009e00680170072116c8c7878b07b614b448e8026807300e400b803d0182132c0204039802e00e4020c66902e100e600b82a70019005e0278017001a013402082e9007201240604017808e005c0068451231d013e00b82a301fd0106006804d0082))) (q (q (ReplayFast.packedGroup 4 0x15fc015808f108606140258dd3227e035415e801302ca057c1d985550045004e0bf82bd09a2449c2b084b311a6384c03b90c706622b2a007c007098e10a423580ff01a602ac2498bb90ef62e12003c00700350036363800e8007000c015800d03e100462b88fef0dca01cc31680db004d003e37f8178801b00ac006800502890036001800b805619540f880070df6006c3f4838101fe1bfc8a281790f4a1b1c3e240098dba029a001c02b000600240998189001603fa001c6ff00060564015800d000a03bc0d8806b173d00360158133000603fc004800b819e00ac0ad8f030275002601580be800700ac00181890059000e01580bf005605ac00180b50e7204ca001c131000e16140bc8003018214a41e88223001217ec3068f770f961af4343868d0eea1e92004c00300d600142668009001600340eb80170292001c02f81c5000a133405c878b1eb6455405987bf007219c42cf87f7001d002e5e2800a80130044006811700120a52008c1d7109a002e08e80090025000e307807f01ca003420b884d00210006005800100061bfc012400180020254006800311190006006800b015a000c000802100e21e8c0cb918f1246062c2108b491a1e4594374823b01d9002e00c800b0f51006601480030031002e01480030016006637f801e8017) (ReplayFast.packedGroup 3 0x3e0e8843c800300043e880db0019002600481790aca10ac0078d411459003e00a80310002063c0d284cb04e61fec05e857d056e0eec017855f0de500363ee810480130024003c0070dfe05e400685b101fd0036003800f0182123c1ee86ff02f2106c2668013019a036400681ad228a04a405283c30f490036235802b038200347ab4013800e123c37f833d02f1003e00386ff02f2003c20d856f000600ac32a800d23a61fa43f687c50f06004c23c84f70a7a05ac0b680bf1e6a45140324013800e1bfc0bc800d23a61fa43f08fef0f8a37cc2c283d10446003c263852f0006033406c801302c606b446c40138a5e)) (q (ReplayFast.packedGroup 2 0x407f80d3000e06540018667174212643ee81d28007000407f80d31fe100060008565001211c40604001800e00ac00680070056000c007814f0002036c0bc83d10fa21b1c1118011021a1f6c3ae81dc801f001c32a80090182000c808889f03ba1e0c3f6800f23a605e2004c007005600243ee81f103a5) (ReplayFast.packedGroup 1 0xc000803c800700040c480ff1ffa00ac09d8001800a00040158144800311ac00380010006040407740038016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27293 : (runProg 6 (evenMask 217) (s27293,get4 s27293 0) p27293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h31 h60 h63 h64 h76 h78 h87 h88 h94 h120 h124 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s27293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4057 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,Z6092,Z986,Z986⟩,⟨Z1873,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1873,Z1873⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z188 u76 76),Z4789,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1144 u88 88),(R Z6372 u31 31),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2041,Z2041⟩,(R u113 Z2934 113)⟩,⟨⟨Z363,(R (R Z5002 u12 12) u76 76),Z363,Z363⟩,⟨Z1349,Z6788,Z1349,Z1349⟩,⟨(R u107 Z2227 107),(R Z7803 u31 31),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5392,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1514 u94 94),(R (R (R Z7001 u30 30) u31 31) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4095 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z6148,Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z239 65),Z4896,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1203 23),(R Z6476 u88 88),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2067,(R (R (R Z7643 u30 30) u88 88) u94 94),Z2067,Z2067⟩,Z2990⟩,⟨⟨Z394,(R (R Z5027 u12 12) u76 76),Z394,Z394⟩,⟨Z1393,(R (R (R Z6848 u30 30) u31 31) u94 94),Z1393,Z1393⟩,(R u43 Z2244 43),Z3380⟩,⟨⟨Z772,Z5678,Z772,Z772⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z7062 u16 16),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2509 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R Z6240 u16 16),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1968,(R Z7429 u88 88),Z1968,Z1968⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z294 u78 78),(R (R Z4943 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,(R (R Z6590 u30 30) u94 94),Z1284,Z1284⟩,⟨(R u120 Z2089 120),Z7693,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u14 Z476 14),Z5206,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1414,(R (R Z6892 u30 30) u94 94),Z1414,Z1414⟩,(R u109 Z2314 109),Z3489⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5830,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z7173 u16 16),Z1755,Z1755⟩,(R u49 Z2528 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4703,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R (R Z6314 u30 30) u94 94),Z1096,Z1096⟩,⟨Z1991,(R Z7502 u88 88),Z1991,Z1991⟩,(R u120 Z2869 120)⟩,⟨⟨Z333,(R (R Z4980 u12 12) u76 76),Z333,Z333⟩,⟨Z1311,Z6724,Z1311,Z1311⟩,⟨Z2177,(R (R (R Z7773 u30 30) u31 31) u94 94),Z2177,Z2177⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),Z5361,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6939,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u45 Z2331 45),Z3595⟩,⟨⟨Z926,Z6020,Z926,Z926⟩,⟨(R u107 Z1818 107),(R (R Z7259 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4063 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,Z6110,Z991,Z991⟩,⟨Z1878,(R (R Z7340 u16 16) u88 88),Z1878,Z1878⟩,Z2664⟩,⟨⟨(R Z192 u76 76),Z4797,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1149 23),Z6412,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2047,Z7595,Z2047,Z2047⟩,(R u60 Z2949 60)⟩,⟨⟨Z372,(R (R Z5006 u12 12) u76 76),Z372,Z372⟩,⟨(R Z1356 u94 94),(R Z6798 u31 31),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u107 Z2232 107),Z3317⟩,⟨⟨Z724,Z5438,Z724,Z724⟩,⟨Z1518,(R (R Z7005 u30 30) u94 94),Z1518,Z1518⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4103 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,Z6160,Z1007,Z1007⟩,⟨Z1943,(R Z7380 u16 16),Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨(R u14 Z261 14),(R (R Z4925 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1209 23),Z6546,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2077,(R (R (R (R Z7652 u30 30) u31 31) u88 88) u94 94),Z2077,Z2077⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z403 u88 88),(R (R Z5034 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1398,(R (R Z6852 u30 30) u94 94),Z1398,Z1398⟩,(R u60 (R u43 Z2250 43) 60),Z3418⟩,⟨⟨Z776,Z5712,Z776,Z776⟩,⟨(R u128 Z1658 128),(R (R Z7098 u30 30) u94 94),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2513 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R Z6256 u16 16),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1976,Z7448,Z1976,Z1976⟩,Z2779⟩,⟨⟨(R Z298 u78 78),(R (R Z4947 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1292,(R Z6612 u31 31),Z1292,Z1292⟩,⟨Z2093,(R (R (R Z7733 u30 30) u31 31) u94 94),Z2093,Z2093⟩,(R u45 Z3115 45)⟩,⟨⟨Z505,Z5258,Z505,Z505⟩,⟨(R u60 Z1420 60),Z6907,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2319 109),Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5962,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z7205,Z1770,Z1770⟩,(R u113 Z2549 113),Z3854⟩⟩,⟨⟨⟨Z160,(R (R Z4736 u12 12) u76 76),Z160,Z160⟩,⟨Z1102,Z6328,Z1102,Z1102⟩,⟨Z1995,(R (R Z7522 u30 30) u94 94),Z1995,Z1995⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z347 u87 87),(R (R Z4984 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1321,(R Z6764 u16 16),Z1321,Z1321⟩,⟨Z2202,(R (R Z7778 u30 30) u94 94),Z2202,Z2202⟩,(R u128 Z3185 128)⟩,⟨⟨Z618,Z5368,Z618,Z618⟩,⟨Z1466,(R Z6972 u88 88),Z1466,Z1466⟩,(R u45 Z2335 45),Z3616⟩,⟨⟨Z932,Z6044,Z932,Z932⟩,⟨(R u107 Z1830 107),(R (R Z7295 u16 16) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2603 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4076 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,Z6120,Z995,Z995⟩,⟨Z1886,(R Z7347 u16 16),Z1886,Z1886⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4844,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1155 23),Z6440,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2051,(R (R Z7600 u30 30) u94 94),Z2051,Z2051⟩,(R u60 Z2960 60)⟩,⟨⟨Z380,(R (R Z5013 u12 12) u76 76),Z380,Z380⟩,⟨Z1360,(R Z6819 u88 88),Z1360,Z1360⟩,(R u107 Z2236 107),Z3328⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z5611,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1610,Z7017,Z1610,Z1610⟩,(R u128 Z2477 128),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4115 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z6194,Z1018,Z1018⟩,⟨Z1955,(R Z7399 u88 88),Z1955,Z1955⟩,(R Z2756 u56 56)⟩,⟨⟨Z270,(R (R Z4931 u12 12) u76 76),Z270,Z270⟩,⟨Z1254,(R (R (R Z6570 u30 30) u31 31) u94 94),Z1254,Z1254⟩,⟨(R u120 Z2081 120),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z5042 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z6858 u31 31),Z1404,Z1404⟩,(R (R Z2294 u76 76) u124 124),Z3456⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5756,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7119 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2518 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4560,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R Z6266 u16 16),Z1077,Z1077⟩,⟨Z1982,(R (R Z7456 u30 30) u94 94),Z1982,Z1982⟩,(R u63 (R u23 Z2802 23) 63)⟩,⟨⟨Z309,(R (R Z4955 u12 12) u76 76),Z309,Z309⟩,⟨Z1301,Z6630,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7737 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z510 u78 78),Z5271,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1428 60),(R Z6919 u16 16),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2323 109),Z3553⟩,⟨⟨Z906,Z5980,Z906,Z906⟩,⟨Z1775,Z7225,Z1775,Z1775⟩,(R u113 Z2553 113),Z3861⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4741 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1111,Z6338,Z1111,Z1111⟩,⟨(R Z2017 u47 47),(R (R Z7532 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z351 u87 87),(R (R Z4991 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1335,(R Z6773 u16 16),Z1335,Z1335⟩,⟨Z2206,(R (R Z7784 u30 30) u94 94),Z2206,Z2206⟩,(R u128 Z3198 128)⟩,⟨⟨(R u45 Z634 45),Z5375,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,Z6982,Z1503,Z1503⟩,(R u45 (R u14 Z2339 14) 45),Z3632⟩,⟨⟨Z960,(R (R Z6066 u30 30) u94 94),Z960,Z960⟩,⟨Z1849,(R Z7305 u16 16),Z1849,Z1849⟩,(R u113 Z2613 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4083 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R (R Z6134 u30 30) u94 94),Z999,Z999⟩,⟨Z1890,(R (R (R Z7364 u16 16) u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z231 65),Z4860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1164 23),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2058,(R Z7610 u31 31),Z2058,Z2058⟩,Z2978⟩,⟨⟨Z386,(R (R Z5019 u12 12) u76 76),Z386,Z386⟩,⟨(R (R Z1385 u31 31) u59 59),(R Z6824 u88 88),(R (R Z1385 u31 31) u59 59),(R (R Z1385 u31 31) u59 59)⟩,(R u107 Z2240 107),Z3357⟩,⟨⟨Z756,Z5626,Z756,Z756⟩,⟨Z1625,(R Z7054 u16 16),Z1625,Z1625⟩,(R u49 Z2505 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z6218,Z1025,Z1025⟩,⟨Z1962,Z7406,Z1962,Z1962⟩,(R u120 Z2764 120)⟩,⟨⟨Z285,(R (R Z4939 u12 12) u76 76),Z285,Z285⟩,⟨Z1278,(R (R Z6582 u30 30) u94 94),Z1278,Z1278⟩,⟨(R u120 Z2085 120),(R Z7667 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z440 65),Z5200,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z6885 u16 16),Z1410,Z1410⟩,(R u45 Z2310 45),Z3463⟩,⟨⟨(R Z828 u76 76),Z5766,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7139 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2524 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u87 87),Z6296,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,Z7468,Z1987,Z1987⟩,(R u120 Z2819 120)⟩,⟨⟨(R u23 Z320 23),(R (R Z4960 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1306,Z6682,Z1306,Z1306⟩,⟨Z2155,Z7755,Z2155,Z2155⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z530 43),Z5352,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1444,(R Z6926 u16 16),Z1444,Z1444⟩,(R u109 Z2327 109),Z3572⟩,⟨⟨Z921,(R (R Z5996 u30 30) u94 94),Z921,Z921⟩,⟨Z1781,(R Z7236 u88 88),Z1781,Z1781⟩,(R u113 Z2557 113),Z3868⟩⟩,⟨⟨⟨Z177,Z4768,Z177,Z177⟩,⟨Z1131,Z6364,Z1131,Z1131⟩,⟨(R Z2022 u47 47),(R (R Z7536 u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u113 Z2921 113)⟩,⟨⟨Z356,(R (R Z4995 u12 12) u76 76),Z356,Z356⟩,⟨Z1342,Z6779,Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R (R Z7791 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u109 Z663 109),Z5382,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,Z6994,Z1507,Z1507⟩,(R u109 Z2360 109),Z3641⟩,⟨⟨Z982,Z6078,Z982,Z982⟩,⟨Z1856,(R Z7317 u16 16),Z1856,Z1856⟩,Z2626,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4059 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),Z6102,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,(R (R (R Z7335 u16 16) u31 31) u88 88),Z1875,Z1875⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z189 u76 76),Z4790,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6382,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2043,Z7578,Z2043,Z2043⟩,(R u113 Z2937 113)⟩,⟨⟨Z365,(R (R Z5003 u12 12) u76 76),Z365,Z365⟩,⟨Z1353,(R Z6794 u88 88),Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R Z7815 u31 31),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z5401,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1515 u94 94),(R (R Z7002 u30 30) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4096 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,Z6152,Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R (R Z7372 u16 16) u31 31),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z244,(R (R Z4921 u12 12) u76 76),Z244,Z244⟩,⟨(R u23 Z1204 23),(R (R Z6498 u30 30) u94 94),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R Z2072 u56 56),(R Z7646 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2991⟩,⟨⟨Z397,(R (R Z5029 u12 12) u76 76),Z397,Z397⟩,⟨Z1394,(R (R Z6849 u30 30) u94 94),Z1394,Z1394⟩,(R u60 (R u43 Z2245 43) 60),Z3399⟩,⟨⟨Z773,Z5691,Z773,Z773⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z7065 u16 16),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u113 Z2510 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4294,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R Z6244 u16 16),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1970,Z7434,Z1970,Z1970⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z295 u78 78),(R (R Z4944 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1286,(R (R Z6592 u30 30) u94 94),Z1286,Z1286⟩,⟨Z2090,(R (R Z7699 u30 30) u94 94),Z2090,Z2090⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u14 Z478 14),Z5245,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1415,Z6895,Z1415,Z1415⟩,(R u109 Z2315 109),Z3491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5882,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1756,Z1756⟩,(R u49 Z2529 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z6316 u30 30) u94 94),Z1098,Z1098⟩,⟨Z1992,(R (R (R Z7503 u30 30) u88 88) u94 94),Z1992,Z1992⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z335,(R (R Z4981 u12 12) u76 76),Z335,Z335⟩,⟨Z1315,(R Z6732 u16 16),Z1315,Z1315⟩,⟨Z2178,(R (R (R Z7774 u30 30) u31 31) u94 94),Z2178,Z2178⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z557 107),Z5365,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z6950 u30 30) u94 94),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u45 Z2332 45),Z3613⟩,⟨⟨Z927,Z6030,Z927,Z927⟩,⟨(R u107 Z1819 107),(R (R Z7261 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2579 49),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4070 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z6112,Z992,Z992⟩,⟨Z1879,(R (R Z7341 u16 16) u88 88),Z1879,Z1879⟩,(R u120 Z2666 120)⟩,⟨⟨(R Z193 u76 76),Z4828,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1151 23),(R (R Z6414 u30 30) u94 94),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2048,(R (R (R Z7597 u30 30) u31 31) u94 94),Z2048,Z2048⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z375 u16 16),(R (R Z5007 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,Z6801,Z1357,Z1357⟩,(R u107 Z2233 107),Z3324⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5494,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1599,(R (R Z7006 u30 30) u94 94),Z1599,Z1599⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4104 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,(R Z6170 u16 16),Z1008,Z1008⟩,⟨Z1946,(R Z7383 u16 16),Z1946,Z1946⟩,Z2731⟩,⟨⟨(R u14 Z262 14),(R (R Z4926 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1213,Z6552,Z1213,Z1213⟩,⟨(R u120 Z2078 120),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z404 u88 88),(R (R Z5036 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1399,(R (R Z6853 u30 30) u94 94),Z1399,Z1399⟩,(R u107 Z2269 107),Z3451⟩,⟨⟨Z811,Z5715,Z811,Z811⟩,⟨(R u128 Z1661 128),(R Z7108 u88 88),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u113 Z2515 113),Z3765⟩⟩,⟨⟨⟨Z87,Z4462,Z87,Z87⟩,⟨Z1042,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1042,Z1042⟩,⟨Z1979,(R (R (R Z7453 u30 30) u31 31) u94 94),Z1979,Z1979⟩,Z2780⟩,⟨⟨(R Z299 u78 78),(R (R Z4950 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1293,(R Z6616 u31 31),Z1293,Z1293⟩,⟨(R u120 Z2094 120),(R (R Z7734 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5268,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u60 Z1422 60),(R (R Z6908 u30 30) u94 94),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2320 109),Z3540⟩,⟨⟨Z883,(R Z5968 u16 16),Z883,Z883⟩,⟨Z1771,Z7216,Z1771,Z1771⟩,(R u113 Z2550 113),Z3858⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4738 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,Z6330,Z1105,Z1105⟩,⟨Z1996,(R Z7523 u31 31),Z1996,Z1996⟩,(R u120 Z2878 120)⟩,⟨⟨Z348,(R (R Z4985 u12 12) u76 76),Z348,Z348⟩,⟨Z1322,(R (R Z6767 u16 16) u88 88),Z1322,Z1322⟩,⟨Z2203,(R (R Z7779 u30 30) u94 94),Z2203,Z2203⟩,(R u128 Z3186 128)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5371,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R (R Z6973 u30 30) u88 88) u94 94),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,(R u45 (R u14 Z2336 14) 45),Z3618⟩,⟨⟨Z933,Z6046,Z933,Z933⟩,⟨Z1833,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1833,Z1833⟩,(R u113 Z2604 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4080 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,(R Z6124 u88 88),Z996,Z996⟩,⟨Z1887,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1887,Z1887⟩,Z2681⟩,⟨⟨(R u65 Z225 65),Z4847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),(R Z6454 u88 88),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2053,(R (R Z7601 u30 30) u94 94),Z2053,Z2053⟩,(R u60 Z2961 60)⟩,⟨⟨Z381,(R (R Z5014 u12 12) u76 76),Z381,Z381⟩,⟨Z1362,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1362,Z1362⟩,(R u107 Z2237 107),Z3351⟩,⟨⟨Z752,Z5615,Z752,Z752⟩,⟨(R (R Z1620 u87 87) u127 127),Z7022,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u128 Z2480 128),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4116 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R (R Z6198 u30 30) u94 94),Z1019,Z1019⟩,⟨Z1956,Z7401,Z1956,Z1956⟩,(R Z2757 u56 56)⟩,⟨⟨Z276,(R (R Z4932 u12 12) u76 76),Z276,Z276⟩,⟨Z1255,(R (R (R Z6572 u30 30) u31 31) u94 94),Z1255,Z1255⟩,⟨Z2082,(R (R (R Z7657 u30 30) u88 88) u94 94),Z2082,Z2082⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z420 1),(R (R Z5045 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,Z6863,Z1407,Z1407⟩,(R u45 Z2300 45),Z3458⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5759,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7128 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2519 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4568,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1088,(R Z6276 u16 16),Z1088,Z1088⟩,⟨Z1984,(R (R Z7457 u30 30) u94 94),Z1984,Z1984⟩,(R u63 (R u23 Z2805 23) 63)⟩,⟨⟨(R u23 Z310 23),(R (R Z4956 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1302,Z6638,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7739 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5272,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u60 Z1431 60),(R (R Z6920 u16 16) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2324 109),Z3559⟩,⟨⟨Z907,(R Z5984 u88 88),Z907,Z907⟩,⟨Z1778,(R Z7227 u88 88),Z1778,Z1778⟩,(R u113 Z2554 113),Z3863⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4745 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1114,Z6340,Z1114,Z1114⟩,⟨(R Z2018 u47 47),(R (R Z7533 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2893⟩,⟨⟨(R Z352 u87 87),(R (R Z4992 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1336,(R Z6774 u16 16),Z1336,Z1336⟩,⟨(R u43 Z2212 43),(R (R Z7785 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u109 Z657 109),Z5376,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1504,(R (R Z6983 u30 30) u94 94),Z1504,Z1504⟩,(R u109 Z2356 109),Z3633⟩,⟨⟨Z970,(R (R Z6068 u30 30) u94 94),Z970,Z970⟩,⟨Z1850,(R (R Z7308 u16 16) u88 88),Z1850,Z1850⟩,(R u113 Z2614 113),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4084 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1000,(R (R Z6136 u30 30) u94 94),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z232 65),Z4861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1167 23),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2060,(R Z7633 u88 88),Z2060,Z2060⟩,Z2979⟩,⟨⟨Z388,(R (R Z5021 u12 12) u76 76),Z388,Z388⟩,⟨Z1387,(R (R Z6839 u30 30) u94 94),Z1387,Z1387⟩,(R u107 Z2241 107),Z3359⟩,⟨⟨Z758,Z5636,Z758,Z758⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z7056 u16 16) u88 88),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,(R u113 Z2506 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z6222,Z1029,Z1029⟩,⟨Z1964,(R (R Z7414 u30 30) u94 94),Z1964,Z1964⟩,Z2770⟩,⟨⟨Z286,(R (R Z4940 u12 12) u76 76),Z286,Z286⟩,⟨Z1279,(R (R Z6584 u30 30) u94 94),Z1279,Z1279⟩,⟨Z2086,(R Z7668 u88 88),Z2086,Z2086⟩,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z449 65),Z5201,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z6887,Z1411,Z1411⟩,(R u45 Z2311 45),Z3465⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5772,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1731,(R (R Z7141 u30 30) u94 94),Z1731,Z1731⟩,(R u49 Z2525 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1093,Z6300,Z1093,Z1093⟩,⟨Z1988,Z7469,Z1988,Z1988⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z328,(R (R Z4961 u12 12) u76 76),Z328,Z328⟩,⟨Z1307,Z6713,Z1307,Z1307⟩,⟨Z2173,(R (R (R Z7770 u30 30) u31 31) u94 94),Z2173,Z2173⟩,(R Z3153 u127 127)⟩,⟨⟨(R u43 Z531 43),Z5355,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1450,(R Z6929 u16 16),Z1450,Z1450⟩,(R u109 Z2328 109),Z3575⟩,⟨⟨Z922,(R Z5998 u31 31),Z922,Z922⟩,⟨Z1782,(R (R Z7239 u30 30) u94 94),Z1782,Z1782⟩,(R u113 Z2558 113),Z3873⟩⟩,⟨⟨⟨Z179,Z4774,Z179,Z179⟩,⟨Z1140,(R (R Z6366 u30 30) u94 94),Z1140,Z1140⟩,⟨Z2034,Z7546,Z2034,Z2034⟩,(R u113 Z2924 113)⟩,⟨⟨Z357,(R (R Z4996 u12 12) u76 76),Z357,Z357⟩,⟨Z1343,(R Z6781 u88 88),Z1343,Z1343⟩,⟨(R u43 Z2223 43),(R (R Z7792 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u109 Z664 109),Z5383,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1509,Z6995,Z1509,Z1509⟩,(R u109 Z2361 109),Z3652⟩,⟨⟨(R Z983 u87 87),Z6080,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1859,(R (R Z7320 u16 16) u88 88),Z1859,Z1859⟩,Z2628,(R (R Z4053 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4061 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z6106 u16 16),Z989,Z989⟩,⟨Z1876,(R (R Z7337 u16 16) u88 88),Z1876,Z1876⟩,(R u120 Z2660 120)⟩,⟨⟨Z190,Z4792,Z190,Z190⟩,⟨(R Z1146 u94 94),Z6384,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2044,Z7586,Z2044,Z2044⟩,Z2942⟩,⟨⟨Z366,(R (R Z5004 u12 12) u76 76),Z366,Z366⟩,⟨(R Z1354 u94 94),Z6796,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2229 107),Z7820,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5406,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1516 u94 94),(R (R Z7003 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z2435,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4100 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z6156,Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R (R Z7373 u16 16) u31 31),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z247,(R (R Z4922 u12 12) u76 76),Z247,Z247⟩,⟨(R u23 Z1206 23),(R (R Z6534 u30 30) u94 94),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z2075 u56 56),(R Z7647 u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z2992⟩,⟨⟨Z401,(R (R Z5030 u12 12) u76 76),Z401,Z401⟩,⟨Z1395,(R (R Z6850 u30 30) u94 94),Z1395,Z1395⟩,(R u43 Z2247 43),Z3412⟩,⟨⟨Z774,Z5700,Z774,Z774⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7073 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2511 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4307,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z6246 u16 16) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1973,(R (R Z7435 u30 30) u94 94),Z1973,Z1973⟩,(R u120 Z2775 120)⟩,⟨⟨Z296,(R (R Z4945 u12 12) u76 76),Z296,Z296⟩,⟨Z1287,(R (R Z6594 u30 30) u94 94),Z1287,Z1287⟩,⟨(R u120 Z2091 120),(R (R Z7701 u30 30) u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3105⟩,⟨⟨(R Z483 u12 12),Z5253,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1417 60),Z6898,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2316 109),Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5956,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R Z7185 u16 16),Z1768,Z1768⟩,(R u49 Z2531 49),Z3817⟩⟩,⟨⟨⟨Z139,(R (R Z4734 u12 12) u76 76),Z139,Z139⟩,⟨Z1099,(R Z6318 u31 31),Z1099,Z1099⟩,⟨Z1993,(R (R Z7504 u31 31) u88 88),Z1993,Z1993⟩,(R u120 Z2872 120)⟩,⟨⟨Z341,(R (R Z4982 u12 12) u76 76),Z341,Z341⟩,⟨Z1316,(R Z6736 u88 88),Z1316,Z1316⟩,⟨Z2200,(R (R Z7776 u30 30) u94 94),Z2200,Z2200⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z558 107),Z5366,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6956,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u45 (R u14 Z2333 14) 45),Z3614⟩,⟨⟨Z930,Z6032,Z930,Z930⟩,⟨(R u107 Z1827 107),(R (R Z7263 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2588 49),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4072 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,Z6114,Z993,Z993⟩,⟨Z1884,(R Z7343 u16 16),Z1884,Z1884⟩,(R u120 Z2667 120)⟩,⟨⟨(R u1 Z195 1),Z4833,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1152 23),(R (R Z6416 u30 30) u94 94),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,(R (R Z7598 u30 30) u94 94),Z2049,Z2049⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z377 u16 16),(R (R Z5010 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1358 u94 94),(R (R Z6809 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u107 Z2234 107),Z3325⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5497,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1601,(R (R Z7007 u30 30) u94 94),Z1601,Z1601⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4113 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z6174,Z1009,Z1009⟩,⟨Z1949,(R Z7386 u16 16),Z1949,Z1949⟩,Z2734⟩,⟨⟨(R u14 Z265 14),(R (R Z4927 u12 12) u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1215,Z6558,Z1215,Z1215⟩,⟨Z2079,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2079,Z2079⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z405 u88 88),(R (R Z5037 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1401,(R Z6856 u31 31),Z1401,Z1401⟩,(R u107 Z2270 107),Z3452⟩,⟨⟨Z812,Z5753,Z812,Z812⟩,⟨(R u128 Z1670 128),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u113 Z2516 113),Z3767⟩⟩,⟨⟨⟨Z88,Z4508,Z88,Z88⟩,⟨(R u23 Z1044 23),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1980,(R (R Z7454 u30 30) u94 94),Z1980,Z1980⟩,Z2785⟩,⟨⟨Z300,(R (R Z4953 u12 12) u76 76),Z300,Z300⟩,⟨Z1296,(R Z6618 u31 31),Z1296,Z1296⟩,⟨(R u120 Z2095 120),(R (R Z7735 u30 30) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5269,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1424,Z6915,Z1424,Z1424⟩,(R u109 Z2321 109),Z3546⟩,⟨⟨Z904,Z5972,Z904,Z904⟩,⟨Z1772,Z7217,Z1772,Z1772⟩,(R u113 Z2551 113),Z3859⟩⟩,⟨⟨⟨Z164,(R (R Z4739 u12 12) u76 76),Z164,Z164⟩,⟨Z1107,Z6332,Z1107,Z1107⟩,⟨Z2000,Z7526,Z2000,Z2000⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z4986 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1323,(R Z6769 u16 16),Z1323,Z1323⟩,⟨Z2204,(R (R Z7782 u30 30) u94 94),Z2204,Z2204⟩,(R u128 Z3195 128)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5373,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R Z6974 u31 31) u88 88),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,(R u45 Z2337 45),Z3619⟩,⟨⟨Z934,Z6048,Z934,Z934⟩,⟨Z1837,(R Z7300 u16 16),Z1837,Z1837⟩,(R u113 Z2605 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4081 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,Z6130,Z997,Z997⟩,⟨Z1888,(R (R (R (R Z7362 u16 16) u30 30) u31 31) u94 94),Z1888,Z1888⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z226 65),Z4857,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),(R Z6456 u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2054,(R (R Z7602 u30 30) u94 94),Z2054,Z2054⟩,(R u60 Z2962 60)⟩,⟨⟨Z383,(R (R Z5015 u12 12) u76 76),Z383,Z383⟩,⟨Z1374,(R (R Z6821 u31 31) u88 88),Z1374,Z1374⟩,(R u107 Z2238 107),Z3352⟩,⟨⟨Z753,Z5619,Z753,Z753⟩,⟨(R (R Z1622 u87 87) u127 127),Z7043,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u128 Z2481 128),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4214,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z6206,Z1023,Z1023⟩,⟨Z1957,(R (R Z7402 u30 30) u94 94),Z1957,Z1957⟩,(R u120 Z2762 120)⟩,⟨⟨Z277,(R (R Z4935 u12 12) u76 76),Z277,Z277⟩,⟨Z1275,(R (R Z6574 u30 30) u94 94),Z1275,Z1275⟩,⟨(R u120 Z2083 120),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z5049 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z6864,Z1408,Z1408⟩,(R u45 Z2301 45),Z3460⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5761,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7131,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2521 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u87 87),(R Z6284 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1985,(R (R Z7458 u30 30) u94 94),Z1985,Z1985⟩,(R u63 (R u23 Z2807 23) 63)⟩,⟨⟨(R u23 Z314 23),(R (R Z4957 u12 12) u76 76),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1304,Z6658,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7748,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z512,Z5275,Z512,Z512⟩,⟨Z1440,(R Z6922 u16 16),Z1440,Z1440⟩,(R u109 Z2325 109),Z3560⟩,⟨⟨Z908,Z5992,Z908,Z908⟩,⟨Z1779,(R Z7228 u88 88),Z1779,Z1779⟩,(R u113 Z2555 113),Z3864⟩⟩,⟨⟨⟨Z173,(R (R Z4746 u12 12) u76 76),Z173,Z173⟩,⟨Z1127,Z6352,Z1127,Z1127⟩,⟨(R Z2020 u47 47),(R (R Z7534 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u49 Z2902 49)⟩,⟨⟨Z353,(R (R Z4993 u12 12) u76 76),Z353,Z353⟩,⟨Z1337,(R Z6776 u16 16),Z1337,Z1337⟩,⟨(R u43 Z2214 43),(R (R Z7787 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u109 Z659 109),Z5377,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1505,Z6990,Z1505,Z1505⟩,(R u109 Z2357 109),Z3635⟩,⟨⟨Z971,(R Z6072 u31 31),Z971,Z971⟩,⟨Z1852,(R Z7310 u16 16),Z1852,Z1852⟩,(R u113 Z2616 113),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4089 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,(R Z6138 u31 31),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z233 65),Z4866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u23 Z1174 23) u31 31),(R (R Z6462 u31 31) u88 88),(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨Z2062,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2062,Z2062⟩,Z2982⟩,⟨⟨Z390,(R (R Z5023 u12 12) u76 76),Z390,Z390⟩,⟨Z1388,(R Z6840 u31 31),Z1388,Z1388⟩,Z2242,Z3375⟩,⟨⟨Z761,Z5645,Z761,Z761⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z7059 u16 16) u30 30) u94 94),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,(R u113 Z2507 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R Z6236 u16 16),Z1030,Z1030⟩,⟨Z1965,(R Z7424 u88 88),Z1965,Z1965⟩,(R u120 Z2771 120)⟩,⟨⟨Z289,(R (R Z4941 u12 12) u76 76),Z289,Z289⟩,⟨Z1281,(R (R Z6586 u30 30) u94 94),Z1281,Z1281⟩,⟨(R u120 Z2087 120),(R Z7673 u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z455,Z5202,Z455,Z455⟩,⟨Z1412,(R Z6889 u88 88),Z1412,Z1412⟩,(R (R u45 Z2312 45) u47 47),Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5774,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R (R Z7142 u30 30) u94 94),Z1742,Z1742⟩,(R u49 Z2526 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1094 u87 87),(R Z6304 u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,Z7474,Z1989,Z1989⟩,(R u120 Z2867 120)⟩,⟨⟨Z330,(R (R Z4964 u12 12) u76 76),Z330,Z330⟩,⟨Z1309,(R Z6719 u88 88),Z1309,Z1309⟩,⟨Z2175,(R (R (R Z7771 u30 30) u31 31) u94 94),Z2175,Z2175⟩,Z3158⟩,⟨⟨(R u107 Z551 107),Z5356,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u76 76),(R Z6930 u16 16),(R Z1460 u76 76),(R Z1460 u76 76)⟩,Z2329,Z3589⟩,⟨⟨Z923,(R Z6000 u31 31),Z923,Z923⟩,⟨(R u43 Z1789 43),(R (R Z7248 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2574,Z3874⟩⟩,⟨⟨⟨Z180,Z4787,Z180,Z180⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z6368 u30 30) u94 94),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2035,Z7547,Z2035,Z2035⟩,(R u113 Z2928 113)⟩,⟨⟨Z359,(R (R Z4997 u12 12) u76 76),Z359,Z359⟩,⟨Z1347,(R (R Z6784 u30 30) u94 94),Z1347,Z1347⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R Z7797 u31 31),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63)⟩,⟨⟨(R Z665 u78 78),Z5385,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1510,Z6997,Z1510,Z1510⟩,(R u109 Z2363 109),Z3672⟩,⟨⟨(R Z984 u87 87),Z6084,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1866,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1866,Z1866⟩,(R u60 Z2636 60),(R (R Z4055 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4062 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z6108 u16 16),Z990,Z990⟩,⟨Z1877,(R (R Z7338 u16 16) u88 88),Z1877,Z1877⟩,(R u120 Z2661 120)⟩,⟨⟨(R Z191 u76 76),Z4794,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6390,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2046,(R (R Z7588 u30 30) u94 94),Z2046,Z2046⟩,Z2946⟩,⟨⟨Z369,(R (R Z5005 u12 12) u76 76),Z369,Z369⟩,⟨(R Z1355 u94 94),(R (R Z6797 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2230 107),Z7824,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5410,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R Z1517 u94 94),(R (R Z7004 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z2457 u16 16) u47 47),Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4101 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z6158,Z1006,Z1006⟩,⟨Z1939,(R Z7377 u16 16),Z1939,Z1939⟩,(R u113 Z2725 113)⟩,⟨⟨(R u14 Z256 14),(R (R Z4924 u12 12) u76 76),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1207 23),(R (R Z6536 u30 30) u94 94),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2076,(R Z7650 u88 88),Z2076,Z2076⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z402 u88 88),(R (R Z5031 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1397,(R (R Z6851 u30 30) u94 94),Z1397,Z1397⟩,(R u60 (R u43 Z2248 43) 60),Z3415⟩,⟨⟨Z775,Z5711,Z775,Z775⟩,⟨Z1657,(R (R Z7086 u30 30) u94 94),Z1657,Z1657⟩,(R u113 Z2512 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R (R Z6248 u16 16) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1975,(R (R Z7444 u30 30) u94 94),Z1975,Z1975⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z297 u78 78),(R (R Z4946 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1290,(R Z6608 u31 31),Z1290,Z1290⟩,⟨(R u120 Z2092 120),(R (R Z7703 u30 30) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z495,Z5256,Z495,Z495⟩,⟨Z1418,Z6906,Z1418,Z1418⟩,(R u109 Z2317 109),Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R (R Z7193 u30 30) u94 94),Z1769,Z1769⟩,(R u49 Z2532 49),Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4735 u12 12) u76 76),Z141,Z141⟩,⟨Z1101,(R Z6320 u31 31),Z1101,Z1101⟩,⟨Z1994,(R Z7507 u88 88),Z1994,Z1994⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z344,(R (R Z4983 u12 12) u76 76),Z344,Z344⟩,⟨Z1317,(R (R Z6739 u30 30) u94 94),Z1317,Z1317⟩,⟨Z2201,(R (R Z7777 u30 30) u94 94),Z2201,Z2201⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z559 u76 76),Z5367,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z6962 u30 30) u94 94),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u45 Z2334 45),Z3615⟩,⟨⟨Z931,(R Z6040 u16 16),Z931,Z931⟩,⟨(R u107 Z1828 107),(R Z7294 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2602 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4074 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,Z6116,Z994,Z994⟩,⟨Z1885,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1885,Z1885⟩,(R u120 Z2673 120)⟩,⟨⟨(R u1 Z200 1),Z4836,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1154 23),(R Z6420 u31 31),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2050,(R (R Z7599 u30 30) u94 94),Z2050,Z2050⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z379 u16 16),(R (R Z5012 u12 12) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1359 u94 94),(R Z6810 u31 31),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u107 Z2235 107),Z3326⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5598,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1604,Z7016,Z1604,Z1604⟩,(R u128 Z2473 128),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4114 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,Z6178,Z1017,Z1017⟩,⟨Z1953,(R Z7395 u16 16),Z1953,Z1953⟩,Z2754⟩,⟨⟨(R u14 Z267 14),(R (R Z4929 u12 12) u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1227 u56 56),Z6560,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2080,(R (R (R Z7655 u30 30) u88 88) u94 94),Z2080,Z2080⟩,Z2997⟩,⟨⟨(R u1 Z408 1),(R (R Z5040 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R Z6857 u31 31),Z1403,Z1403⟩,(R u107 Z2273 107),Z3454⟩,⟨⟨Z813,Z5755,Z813,Z813⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z7112 u88 88),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u113 Z2517 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4556,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,(R (R Z6264 u16 16) u31 31),Z1076,Z1076⟩,⟨Z1981,(R (R Z7455 u30 30) u94 94),Z1981,Z1981⟩,Z2787⟩,⟨⟨(R u23 Z308 23),(R (R Z4954 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1299,(R Z6620 u31 31),Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7736 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5270,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u60 Z1426 60),(R Z6917 u16 16),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2322 109),Z3547⟩,⟨⟨Z905,Z5976,Z905,Z905⟩,⟨Z1774,(R (R Z7218 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2552 113),Z3860⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4740 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1108,Z6334,Z1108,Z1108⟩,⟨Z2006,(R (R (R Z7531 u30 30) u31 31) u94 94),Z2006,Z2006⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R Z350 u87 87),(R (R Z4989 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1327,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1327,Z1327⟩,⟨Z2205,(R (R Z7783 u30 30) u94 94),Z2205,Z2205⟩,(R u128 Z3196 128)⟩,⟨⟨(R u45 Z631 45),Z5374,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1491 u30 30),(R Z6976 u88 88),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 (R u14 Z2338 14) 45),Z3620⟩,⟨⟨(R u23 Z941 23),(R Z6054 u88 88),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1841,(R Z7302 u16 16),Z1841,Z1841⟩,(R u113 Z2612 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4082 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z6132,Z998,Z998⟩,⟨Z1889,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1889,Z1889⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z227 65),Z4859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2056,(R (R Z7603 u30 30) u94 94),Z2056,Z2056⟩,Z2965⟩,⟨⟨Z384,(R (R Z5016 u12 12) u76 76),Z384,Z384⟩,⟨(R (R Z1382 u31 31) u59 59),(R Z6822 u88 88),(R (R Z1382 u31 31) u59 59),(R (R Z1382 u31 31) u59 59)⟩,(R u107 Z2239 107),Z3353⟩,⟨⟨Z755,Z5623,Z755,Z755⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z7044 u30 30) u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,Z2483,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,Z6214,Z1024,Z1024⟩,⟨Z1959,Z7405,Z1959,Z1959⟩,(R u120 Z2763 120)⟩,⟨⟨Z283,(R (R Z4937 u12 12) u76 76),Z283,Z283⟩,⟨Z1276,(R (R Z6578 u30 30) u94 94),Z1276,Z1276⟩,⟨Z2084,(R (R Z7665 u31 31) u88 88),Z2084,Z2084⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u65 Z437 65),Z5197,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,Z6869,Z1409,Z1409⟩,(R u45 Z2309 45),Z3462⟩,⟨⟨(R Z827 u78 78),Z5763,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7137 u30 30) u31 31) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2523 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4584,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1090 u87 87),(R Z6286 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(R (R Z7459 u30 30) u94 94),Z1986,Z1986⟩,(R u120 Z2816 120)⟩,⟨⟨(R u23 Z317 23),(R (R Z4959 u12 12) u76 76),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1305,Z6680,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7750,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z525 43),Z5296,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1441,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1441,Z1441⟩,(R u109 Z2326 109),Z3561⟩,⟨⟨Z920,(R (R Z5994 u30 30) u94 94),Z920,Z920⟩,⟨Z1780,(R (R (R Z7229 u30 30) u88 88) u94 94),Z1780,Z1780⟩,(R u113 Z2556 113),Z3866⟩⟩,⟨⟨⟨Z174,(R (R Z4749 u12 12) u76 76),Z174,Z174⟩,⟨Z1128,(R Z6356 u88 88),Z1128,Z1128⟩,⟨(R Z2021 u47 47),(R (R Z7535 u30 30) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u49 Z2911 49)⟩,⟨⟨Z354,(R (R Z4994 u12 12) u76 76),Z354,Z354⟩,⟨Z1341,(R Z6777 u16 16),Z1341,Z1341⟩,⟨(R u43 Z2216 43),(R (R Z7788 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u109 Z660 109),Z5380,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,(R (R Z6992 u30 30) u94 94),Z1506,Z1506⟩,(R u109 Z2358 109),Z3639⟩,⟨⟨Z972,Z6074,Z972,Z972⟩,⟨Z1853,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2617 113),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4093 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z6144,Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z237 65),Z4881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1202 23),(R (R Z6464 u31 31) u88 88),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2064,(R Z7641 u88 88),Z2064,Z2064⟩,Z2989⟩,⟨⟨Z392,(R (R Z5024 u12 12) u76 76),Z392,Z392⟩,⟨Z1391,Z6843,Z1391,Z1391⟩,(R u43 Z2243 43),Z3378⟩,⟨⟨Z764,Z5667,Z764,Z764⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z7060 u16 16) u31 31),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2508 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4278,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R Z6238 u16 16),Z1031,Z1031⟩,⟨Z1967,(R (R (R Z7425 u30 30) u88 88) u94 94),Z1967,Z1967⟩,(R u120 Z2772 120)⟩,⟨⟨Z292,(R (R Z4942 u12 12) u76 76),Z292,Z292⟩,⟨Z1283,(R (R Z6588 u30 30) u94 94),Z1283,Z1283⟩,⟨Z2088,(R (R Z7688 u30 30) u94 94),Z2088,Z2088⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨Z1413,Z6891,Z1413,Z1413⟩,(R u109 Z2313 109),Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5777,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z7143 u30 30) u94 94),Z1754,Z1754⟩,(R u49 Z2527 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4701,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z6312,Z1095,Z1095⟩,⟨Z1990,(R (R Z7492 u30 30) u94 94),Z1990,Z1990⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z331,(R (R Z4979 u12 12) u76 76),Z331,Z331⟩,⟨Z1310,(R (R Z6722 u30 30) u94 94),Z1310,Z1310⟩,⟨Z2176,(R (R (R Z7772 u30 30) u31 31) u94 94),Z2176,Z2176⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5358,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1461 u124 124),(R (R Z6937 u30 30) u94 94),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2330 45),Z3591⟩,⟨⟨Z924,Z6012,Z924,Z924⟩,⟨(R u107 Z1815 107),(R (R Z7258 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575,Z3875⟩⟩,⟨⟨⟨Z186,Z4788,Z186,Z186⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6370 u31 31),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2038,Z7552,Z2038,Z2038⟩,(R u113 Z2930 113)⟩,⟨⟨Z360,(R (R Z5000 u12 12) u76 76),Z360,Z360⟩,⟨Z1348,Z6786,Z1348,Z1348⟩,⟨(R u107 Z2226 107),(R Z7798 u31 31),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5391,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R Z1513 u94 94),Z6999,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3675⟩,⟨⟨(R Z985 u87 87),Z6086,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R (R Z7333 u16 16) u88 88),Z1867,Z1867⟩,(R u60 Z2642 60),(R (R Z4056 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27293 ok27293)
